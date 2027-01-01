module

public import ConLeche.Kernel.PropRead
/- The `#guard`s are EVALUATED, so the module is needed at the meta level too. -/
meta import ConLeche.Kernel.PropRead

public section

/-!
# The head-symbol readers

What `proofPW` and `typeSortPW` answer, per head: the cases of the official kernel's own test of
its counterpart (`tests/elab/kernelIsProof.lean`), on an environment of a few constants and two
structures, the cases where a reader has no answer, and what `headQuery` asks inference for then.
-/

namespace ConLecheTests.PropReadTests

open ConLeche

private def nm (s : String) : Name := .str .anonymous s
private def c (s : String) (us : List Level := []) : Expr := .const (nm s) us
private def prop : Expr := .sort .zero
private def type : Expr := .sort (.succ .zero)
private def one : Level := .succ .zero
private def u : Level := .param (nm "u")
private def v : Level := .param (nm "v")
private def b (i : Nat) : Expr := .bvar i
private def fv (ty : Expr) : Expr := .fvar 0 ty

private def ax (n : String) (ps : List String) (ty : Expr) : Name × ConstantInfo :=
  (nm n, .axiomInfo ⟨nm n, ps.map nm, ty⟩)

private def consts : List (Name × ConstantInfo) := [
  ax "Nat" [] type, ax "True" [] prop, ax "intro" [] (c "True"),
  ax "poly" ["u"] (.forallE (.sort u) (b 0)),
  ax "two" ["u", "v"] (.forallE (.sort (.max u v)) (b 0)),
  ax "arrow" ["u", "v"] (.forallE (.sort u) (.forallE (.sort v) (.forallE (b 1) (b 1)))),
  ax "PropAlias" [] type, ax "aliased" [] (c "PropAlias"), ax "aliasedProof" [] (c "aliased"),
  -- `structure Box.{u} (α : Sort u) where x : α`
  (nm "Box", .indInfo ⟨nm "Box", [nm "u"], .forallE (.sort u) (.sort (.max one u))⟩ {}),
  -- `structure Two.{u} (α : Sort u) where b : Box.{u} α`
  (nm "Two", .indInfo ⟨nm "Two", [nm "u"], .forallE (.sort u) (.sort (.max one u))⟩ {}),
  -- `structure Rel where rel : Nat → Nat → Prop; refl : ∀ a, rel a a; n : Nat`
  (nm "Rel", .indInfo ⟨nm "Rel", [], type⟩ {})]

private def tables : List (Name × ProjTable) := [
  (nm "Box", ⟨nm "Box", [nm "u"], 1, nm "Box.mk", 1, #[b 1]⟩),
  (nm "Two", ⟨nm "Two", [nm "u"], 1, nm "Two.mk", 1, #[.app (c "Box" [u]) (b 1)]⟩),
  (nm "Rel", ⟨nm "Rel", [], 0, nm "Rel.mk", 3,
    #[.forallE (c "Nat") (.forallE (c "Nat") prop),
      .forallE (c "Nat") (.app (.app (.proj (nm "Rel") 0 (b 1)) (b 0)) (b 0)),
      c "Nat"]⟩)]

private def proof (e : Expr) : Option Bool := (proofPW (List.lookup · consts) (List.lookup · tables) e).map (·.isProp)
private def isType (e : Expr) : Option Bool :=
  (typeSortPW (List.lookup · consts) (List.lookup · tables) e).map (·.isProp)

private def five : Expr := .lit (.natVal 5)
private def triv : Expr := c "intro"

-- heads that read no binder
#guard proof triv = some true
#guard proof five = some false
#guard proof (c "True") = some false
#guard proof (c "missing") = none
#guard proof (c "poly") = none
-- the level count is checked
#guard proof (c "intro" [.zero]) = none
#guard proof (.app (c "poly" [.zero, .zero]) (c "True")) = none
-- `let`, λ and β: the body decides
#guard proof (.letE (c "True") triv five) = some false
#guard proof (.letE (c "Nat") five triv) = some true
#guard proof (.letE (c "True") triv (b 0)) = some true
#guard proof (.letE (c "Nat") five (b 0)) = some false
#guard proof (.app (.lam (c "True") five) triv) = some false
#guard proof (.app (.lam (c "True") (b 0)) triv) = some true
#guard proof (.lam (c "Nat") triv) = some true
#guard proof (.lam prop (.lam (b 0) (.lam (c "Nat") (b 1)))) = some true
#guard proof (.lam type (.lam (b 0) (.lam (c "True") (b 1)))) = some false
-- universe-polymorphic constants
#guard proof (.app (c "poly" [.zero]) (c "True")) = some true
#guard proof (.app (c "poly" [one]) (c "Nat")) = some false
#guard proof (.app (c "poly" [.imax one .zero]) (c "True")) = some true
#guard proof (.app (c "two" [.zero, .zero]) (c "True")) = some true
#guard proof (.app (c "two" [.zero, one]) (c "Nat")) = some false
#guard proof (.app (c "two" [one, .zero]) (c "Nat")) = some false
#guard proof (.app (.app (c "arrow" [one, .zero]) (c "Nat")) (c "True")) = some true
#guard proof (.app (.app (c "arrow" [.zero, one]) (c "True")) (c "Nat")) = some false
-- a sort hidden behind a definition
#guard proof (c "aliasedProof") = none
-- projections, at the levels of the subject's structure
private def boxOf (l : Level) (α : Expr) : Expr := .app (c "Box" [l]) α
private def twoOf (l : Level) (α : Expr) : Expr := .app (c "Two" [l]) α
private def bx (e : Expr) : Expr := .proj (nm "Box") 0 e
#guard proof (bx (fv (boxOf .zero (c "True")))) = some true
#guard proof (bx (fv (boxOf one (c "Nat")))) = some false
#guard proof (bx (fv (boxOf u (b 0)))) = some false
#guard proof (bx (.proj (nm "Two") 0 (fv (twoOf .zero (c "True"))))) = some true
#guard proof (bx (.proj (nm "Two") 0 (fv (twoOf one (c "Nat"))))) = some false
#guard proof (.lam (boxOf .zero (c "True")) (bx (b 0))) = some true
#guard proof (.lam (boxOf one (c "Nat")) (bx (b 0))) = some false
#guard proof (.proj (nm "Rel") 1 (fv (c "Rel"))) = some true
#guard proof (.app (.proj (nm "Rel") 1 (fv (c "Rel"))) five) = some true
-- a subject not seen to be in the structure: an answer only where no subject gives a proof
#guard proof (bx (fv (c "Nat"))) = none
#guard proof (.proj (nm "Rel") 1 (fv (c "Nat"))) = none
#guard proof (.proj (nm "Rel") 2 (fv (c "Nat"))) = some false
#guard proof (.proj (nm "Rel") 3 (fv (c "Rel"))) = none
-- types
#guard isType (.app (.app (.proj (nm "Rel") 0 (fv (c "Rel"))) five) five) = some true
#guard isType (.app (.proj (nm "Rel") 0 (fv (c "Rel"))) five) = none
#guard isType (.app (.lam prop (b 0)) (c "True")) = some true
#guard isType (.app (.lam type (b 0)) (c "Nat")) = some false
#guard isType (.letE prop (c "True") (b 0)) = some true
#guard isType (.forallE (.forallE (c "Nat") prop) (.app (b 0) five)) = some true
#guard isType (.sort u) = some false
#guard isType (b 0) = none
#guard isType (.app (c "poly" [.zero, .zero]) (c "True")) = none
-- no types, so no answer, rather than "no proposition"
#guard isType five = none
#guard isType (.lam prop (b 0)) = none

/-! ### The question at a head without an answer -/

private def query (e : Expr) : String :=
  match headQuery (List.lookup · consts) (List.lookup · tables) (proofHead e) with
  | some (.sortOf cv us) => s!"sort of {cv.name} at {us.length}"
  | some (.levelsOf _ S _ pw) => s!"levels of {S}, {pw.isProp}"
  | none => "none"

#guard query (c "aliasedProof") = "sort of aliasedProof at 0"
#guard query (.lam prop (.app (c "aliasedProof") five)) = "sort of aliasedProof at 0"
#guard query (c "aliasedProof" [.zero]) = "none"
#guard query (bx (fv (c "Nat"))) = "levels of Box, false"
#guard query (.lam prop (bx (fv (c "Nat")))) = "levels of Box, false"
#guard query (.proj (nm "Rel") 1 (fv (c "Nat"))) = "levels of Rel, true"
#guard query (.lam prop (bx (b 0))) = "none"
#guard query (fv (c "aliased")) = "none"

end ConLecheTests.PropReadTests

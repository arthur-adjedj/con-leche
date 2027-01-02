module

public import ConLeche.Kernel.PropRead
/- The `#guard`s are EVALUATED, so the module is needed at the meta level too. -/
meta import ConLeche.Kernel.PropRead

public section

/-!
# The head-symbol readers

What `proofPW` and `typeSortPW` answer, per head: the cases of the official kernel's own test of
its counterpart (`tests/elab/kernelIsProof.lean`), on an environment of a few constants, and the
cases where a reader has no answer.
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
  ax "PUnit" ["u"] (.sort u), ax "unit" ["u"] (c "PUnit" [u]),
  ax "PProd" ["u", "v"] (.forallE (.sort u) (.forallE (.sort v) (.sort (.max u v)))),
  ax "two" ["u", "v"] (.app (.app (c "PProd" [u, v]) (c "PUnit" [u])) (c "PUnit" [v])),
  ax "arrow" ["u", "v"] (.forallE (c "PUnit" [u]) (c "PUnit" [v])),
  ax "PropAlias" [] type, ax "aliased" [] (c "PropAlias"), ax "aliasedProof" [] (c "aliased")]

private def proof (e : Expr) : Option Bool := (proofPW (List.lookup · consts) e).map (·.isProp)
private def isType (e : Expr) : Option Bool := (typeSortPW (List.lookup · consts) e).map (·.isProp)

private def five : Expr := .lit (.natVal 5)
private def triv : Expr := c "intro"

-- heads that read no binder
#guard proof triv = some true
#guard proof five = some false
#guard proof (c "True") = some false
#guard proof (c "missing") = none
-- the level count is checked
#guard proof (c "intro" [.zero]) = none
#guard proof (c "unit") = none
#guard isType (c "PUnit" [.zero, .zero]) = none
-- `let`, λ and β: the body decides
#guard proof (.letE (c "True") triv five) = some false
#guard proof (.letE (c "Nat") five triv) = some true
#guard proof (.app (.lam (c "True") five) triv) = some false
#guard proof (.lam (c "Nat") triv) = some true
#guard proof (.lam (c "True") (.lam (c "Nat") (fv (c "True")))) = some true
-- a bound variable
#guard proof (b 0) = none
#guard proof (.letE (c "True") triv (b 0)) = none
#guard proof (.letE (c "Nat") five (b 0)) = none
#guard proof (.app (.lam (c "True") (b 0)) triv) = none
#guard proof (.lam prop (.lam (b 0) (.lam (c "Nat") (b 1)))) = none
#guard proof (.app (c "poly" [.zero]) (c "True")) = none
-- universe-polymorphic constants
#guard proof (c "unit" [.zero]) = some true
#guard proof (c "unit" [one]) = some false
#guard proof (c "unit" [u]) = some false
#guard proof (c "unit" [.imax one .zero]) = some true
#guard proof (c "two" [.zero, .zero]) = some true
#guard proof (c "two" [.zero, one]) = some false
#guard proof (c "two" [one, .zero]) = some false
#guard proof (.app (c "arrow" [one, .zero]) five) = some true
#guard proof (.app (c "arrow" [.zero, one]) triv) = some false
-- a sort hidden behind a definition
#guard proof (c "aliasedProof") = none
-- a projection
#guard proof (.proj (nm "And") 0 (fv (c "True"))) = none
#guard proof (.app (.lam (c "True") (.proj (nm "And") 0 (b 0))) triv) = none
-- types
#guard isType (c "True") = some true
#guard isType (c "Nat") = some false
#guard isType (.sort u) = some false
#guard isType (.forallE (c "Nat") (c "True")) = some true
#guard isType (.forallE (c "True") (c "Nat")) = some false
#guard isType (.app (.lam (c "Nat") (c "True")) five) = some true
#guard isType (.letE (c "Nat") five (c "True")) = some true
#guard isType (.app (fv (.forallE (c "Nat") prop)) five) = some true
#guard isType (.app (fv (.forallE (c "Nat") type)) five) = some false
-- the arity decides where the residual sort is
#guard isType (fv (.forallE (c "Nat") prop)) = none
#guard isType (.app (c "True") five) = none
-- a bound variable or a projection
#guard isType (b 0) = none
#guard isType (.app (.lam prop (b 0)) (c "True")) = none
#guard isType (.letE prop (c "True") (b 0)) = none
#guard isType (.forallE (.forallE (c "Nat") prop) (.app (b 0) five)) = none
#guard isType (.app (.proj (nm "S") 0 (fv (c "S"))) five) = none
-- no types, so no answer, rather than "no proposition"
#guard isType five = none
#guard isType (.lam prop (b 0)) = none

end ConLecheTests.PropReadTests

--#export FastProof.box FastProof.relVar FastProof.relField FastProof.lams FastProof.lets FastProof.unitRel FastProof.unitBeta FastProof.unitLet FastProof.nested
/- Proof irrelevance and the unit-like test (`proofIrrel`, `isPropType`,
   `ConLeche/Kernel/Core.lean`) where a head symbol is no help: each theorem needs a term found to
   be a proof, or a type a proposition, whose head is a projection (at the levels of its subject's
   structure: `box`, `nested`), a variable of a projection's type, or a bound variable, also behind
   a `let` or a β-redex.  The head-symbol readers have no answer there, and inference decides.
   The terms are raw: the elaborator would put the projection functions. -/
import Lean
open Lean Elab Command Meta
namespace FastProof
structure Box.{u} (α : Sort u) : Sort (max 1 u) where
  x : α
structure Rel where
  rel : Nat → Nat → Prop
  refl : ∀ a, rel a a
structure Two.{u} (α : Sort u) : Sort (max 1 u) where
  b : Box.{u} α
structure UnitRel (s : Rel) where
  h : s.rel 5 5
structure UnitBeta where
  h : (fun X : Prop => X) True
structure UnitLet where
  h : let X : Prop := True; X

/-- `name : ∀ xs, lhs = rhs := fun xs => rfl` for the sides `k` gives, kernel check skipped. -/
def mk (name : Name) (k : (Array Expr → Expr → Expr → MetaM Unit) → MetaM Unit) : CommandElabM Unit :=
  liftTermElabM <| k fun xs a b => do
    let α ← inferType a
    let u ← getLevel α
    withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
      name, levelParams := []
      type := ← mkForallFVars xs (mkApp3 (mkConst ``Eq [u]) α a b)
      value := ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [u]) α a) }

def five := mkRawNatLit 5

-- two boxes of a proof: field 0 of `Box.{0}` is a proof
run_cmd mk `FastProof.box fun k => do
  let B := mkApp (mkConst ``Box [0]) (mkConst ``True)
  withLocalDeclD `s B fun s => withLocalDeclD `t B fun t =>
    k #[s, t] (.proj ``Box 0 s) (.proj ``Box 0 t)
-- the same one structure further in, the levels read off `Two`'s field
run_cmd mk `FastProof.nested fun k => do
  let B := mkApp (mkConst ``Two [0]) (mkConst ``True)
  withLocalDeclD `s B fun s => withLocalDeclD `t B fun t =>
    k #[s, t] (.proj ``Box 0 (.proj ``Two 0 s)) (.proj ``Box 0 (.proj ``Two 0 t))
-- two variables whose type is a projection applied
run_cmd mk `FastProof.relVar fun k =>
  withLocalDeclD `s (mkConst ``Rel) fun s => do
    let T := mkApp2 (.proj ``Rel 0 s) five five
    withLocalDeclD `h T fun h => withLocalDeclD `h' T fun h' => k #[s, h, h'] h h'
-- a field whose type is an earlier field applied
run_cmd mk `FastProof.relField fun k =>
  withLocalDeclD `s (mkConst ``Rel) fun s => do
    let T := mkApp2 (.proj ``Rel 0 s) five five
    withLocalDeclD `h T fun h => k #[s, h] h (mkApp (.proj ``Rel 1 s) five)
theorem lams : (fun (P : Nat → Prop) (n : Nat) (h _k : P n) => h) = fun _ _ _ k => k := rfl
theorem lets (p : Prop) (h k : p) : (let q : p := h; q) = (let q : p := k; q) := rfl
theorem unitRel (s : Rel) (a b : UnitRel s) : a = b := rfl
theorem unitBeta (a b : UnitBeta) : a = b := rfl
theorem unitLet (a b : UnitLet) : a = b := rfl
end FastProof

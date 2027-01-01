--#export HeadInferBad.const
/- `head_infer.lean`'s `const` at level 1: `mk.{1} Nat 5` is data, and not `mk.{1} Nat 6`.  The
   sort `Sort u` inferred for `mk`'s type must be read at the levels of the use. -/
import Lean
open Lean Elab Command Meta
namespace HeadInferBad
def U.{u} : Type u := Sort u
def T.{u} (α : Sort u) : U.{u} := α
def mk.{u} (α : Sort u) (a : α) : T α := a
structure Box.{u} (α : Sort u) : Sort (max 1 u) where
  x : α
def B.{u} (α : Sort u) : Sort (max 1 u) := Box α

/-- `name : ∀ xs, a = b := fun xs => rfl`, kernel check skipped. -/
def thm (name : Name) (xs : Array Expr) (α a b : Expr) : MetaM Unit := do
  let u ← getLevel α
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
    name, levelParams := []
    type := ← mkForallFVars xs (mkApp3 (mkConst ``Eq [u]) α a b)
    value := ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [u]) α a) }

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let side (n : Nat) := mkApp2 (mkConst ``mk [1]) nat (mkRawNatLit n)
  thm `HeadInferBad.const #[] (mkApp (mkConst ``T [1]) nat) (side 5) (side 6)
end HeadInferBad

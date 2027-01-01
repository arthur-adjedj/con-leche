--#export HeadInferBad.proj
/- `head_infer.lean`'s `proj` at level 1: field 0 of `s : B.{1} Nat`, which unfolds to
   `Box.{1} Nat`, is data.  The levels must be those of the unfolded type. -/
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
  let S := mkApp (mkConst ``B [1]) nat
  withLocalDeclD `s S fun s => withLocalDeclD `t S fun t =>
    thm `HeadInferBad.proj #[s, t] nat (.proj ``Box 0 s) (.proj ``Box 0 t)
end HeadInferBad

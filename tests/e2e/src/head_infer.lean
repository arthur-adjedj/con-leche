--#export HeadInfer.const HeadInfer.proj
/- Proofs whose head's stored data give no answer, until one inference supplies it
   (`headIsProof`, `ConLeche/Kernel/Core.lean`).  `const`: the sort of the type of `mk` is hidden
   behind `U`; inferred at `mk`'s own level parameter it is `Sort u`, so `mk.{0} p h` is a proof.
   `proj`: the type of `s` is the structure `Box.{0}` only after unfolding `B`. -/
import Lean
open Lean Elab Command Meta
namespace HeadInfer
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
  withLocalDeclD `p (.sort 0) fun p => withLocalDeclD `h p fun h => withLocalDeclD `k p fun k => do
    let c := mkConst ``mk [0]
    thm `HeadInfer.const #[p, h, k] (mkApp (mkConst ``T [0]) p) (mkApp2 c p h) (mkApp2 c p k)
  withLocalDeclD `p (.sort 0) fun p => do
    let S := mkApp (mkConst ``B [0]) p
    withLocalDeclD `s S fun s => withLocalDeclD `t S fun t =>
      thm `HeadInfer.proj #[p, s, t] p (.proj ``Box 0 s) (.proj ``Box 0 t)
end HeadInfer

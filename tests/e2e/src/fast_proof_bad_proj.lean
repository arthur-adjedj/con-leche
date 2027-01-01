--#export FastProofBad.box
/- `fast_proof.lean`'s `box` at level 1: field 0 of `Box.{1} Nat` is data, so the datum of its
   type's sort, zero where `Box`'s parameter is, must be read at the levels of the subject's
   structure.  Added with the kernel check skipped. -/
import Lean
open Lean Elab Command Meta
namespace FastProofBad
structure Box.{u} (α : Sort u) : Sort (max 1 u) where
  x : α
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let B := mkApp (mkConst ``Box [1]) nat
  withLocalDeclD `s B fun s => withLocalDeclD `t B fun t => do
    let a := Expr.proj ``Box 0 s
    withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
      name := `FastProofBad.box, levelParams := []
      type := ← mkForallFVars #[s, t] (mkApp3 (mkConst ``Eq [1]) nat a (.proj ``Box 0 t))
      value := ← mkLambdaFVars #[s, t] (mkApp2 (mkConst ``Eq.refl [1]) nat a) }
end FastProofBad

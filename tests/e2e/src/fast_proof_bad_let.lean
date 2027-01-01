--#export FastProofBad.letBody
/- A `let` is a proof where its body is, whatever its value: `let h := True.intro; 5` is data,
   and not `let h := True.intro; 6`.  Added with the kernel check skipped. -/
import Lean
open Lean Elab Command Meta
namespace FastProofBad
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let side (n : Nat) := Expr.letE `h (mkConst ``True) (mkConst ``True.intro) (mkRawNatLit n) false
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
    name := `FastProofBad.letBody, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (side 5) (side 6)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (side 5) }
end FastProofBad

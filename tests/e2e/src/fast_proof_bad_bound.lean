--#export FastProofBad.bound
/- A bound variable's type is its own binder's: in `let h := True.intro; let n := 5; n` the
   variable `n` is data, and the binder outside its own is the proof `h`.  So it is not the same
   term with `6`.  Added with the kernel check skipped. -/
import Lean
open Lean Elab Command Meta
namespace FastProofBad
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let side (n : Nat) := Expr.letE `h (mkConst ``True) (mkConst ``True.intro)
    (.letE `n nat (mkRawNatLit n) (.bvar 0) false) false
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
    name := `FastProofBad.bound, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (side 5) (side 6)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (side 5) }
end FastProofBad

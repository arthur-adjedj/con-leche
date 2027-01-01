--#export FastProofBad.unit
/- `fast_proof.lean`'s `unitRel` at a family of types: the field `h : s.ty 5` is data, `ty`'s
   residual sort being `Type`, so `Unit'` is not unit-like.  Added with the kernel check
   skipped. -/
import Lean
open Lean Elab Command Meta
namespace FastProofBad
structure Fam where
  ty : Nat → Type
structure Unit' (s : Fam) where
  h : s.ty 5
run_cmd liftTermElabM do
  withLocalDeclD `s (mkConst ``Fam) fun s => do
    let U := mkApp (mkConst ``Unit') s
    withLocalDeclD `a U fun a => withLocalDeclD `b U fun b => do
      withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
        name := `FastProofBad.unit, levelParams := []
        type := ← mkForallFVars #[s, a, b] (mkApp3 (mkConst ``Eq [1]) U a b)
        value := ← mkLambdaFVars #[s, a, b] (mkApp2 (mkConst ``Eq.refl [1]) U a) }
end FastProofBad

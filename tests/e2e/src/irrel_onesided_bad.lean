--#export OneSided.bad
/- `irrel_onesided.lean` with a second component that the memoised `h ≡ k` must not help: the
   pairs `⟨P, h⟩` and `⟨Q, k⟩` of a proposition and its proof are equal only if `P ≡ Q`.  The
   theorem is added with the kernel check skipped. -/
import Lean
open Lean Elab Command
namespace OneSided
def PropTy : Type := Prop
def P : PropTy := True
def Q : PropTy := (0 : Nat) = 0
theorem h : P := trivial
theorem k : Q := rfl
def tag (p : Prop) (_h : p) (n : Nat) : Nat := n

def lhs : Nat × PSigma (fun p : Prop => p) := (tag P h 1, ⟨P, h⟩)
def rhs : Nat × PSigma (fun p : Prop => p) := (tag Q k 1, ⟨Q, k⟩)

/-- `bad : Eq lhs rhs`, both unfolded, by `Eq.refl`. -/
elab "mk_bad" : command => liftCoreM do
  let .defnInfo l ← getConstInfo ``lhs | unreachable!
  let .defnInfo r ← getConstInfo ``rhs | unreachable!
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl {
    name := `OneSided.bad, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) l.type l.value r.value
    value := mkApp2 (mkConst ``Eq.refl [1]) l.type l.value }
mk_bad
end OneSided

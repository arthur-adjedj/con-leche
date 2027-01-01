--#export OneSided.good
/- Proof irrelevance asks one side only to be a proof and compares no types
   (`DefEq.proofIrrel`).  `tag` is a regular definition, so `tag P h 1 ≡ tag Q k 1` compares the
   arguments last to first and meets the proofs `h : P` and `k : Q` of two propositions that are
   not definitionally equal before it meets `P` and `Q`: the first pair succeeds and is memoised,
   the second fails, and the comparison goes on by unfolding `tag`.  `P` and `Q` hide their sort
   behind `PropTy`, so the head-symbol readers are silent and the sort of `h`'s type is
   inferred. -/
namespace OneSided
def PropTy : Type := Prop
def P : PropTy := True
def Q : PropTy := (0 : Nat) = 0
theorem h : P := trivial
theorem k : Q := rfl
def tag (p : Prop) (_h : p) (n : Nat) : Nat := n

theorem good : (tag P h 1, 5) = (tag Q k 1, 5) := rfl
end OneSided

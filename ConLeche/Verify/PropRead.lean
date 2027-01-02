module

public import ConLeche.Kernel.PropRead
public import ConLeche.Verify.Shift

public section

/-!
# The head-symbol prop-ness readers under the verification walks
(task #168)

The readers (`ConLeche/Kernel/PropRead.lean`) look only at head symbols,
arities, stored types and the residual sorts of declared types, none of
which a free-variable shift changes the shape of — so every reader
commutes with `shiftFrom`, which is all the deep-embedding lemma family
(`ConLeche/Verify/Deep.lean`) needs of them.
-/

namespace ConLeche

open Expr

/-- `getD` through a mapped list, the default mapped too. -/
theorem List.getD_map_shiftFrom {p : Nat} (l : List Expr) (i : Nat) (d : Expr) :
    (l.map (shiftFrom p)).getD i (shiftFrom p d) = shiftFrom p (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]

theorem unwrapIdDefs_succ_of_not_const (find? : Name → Option ConstantInfo) {k : Nat}
    {x : Expr} (h : ∀ c us, x.getAppFn ≠ .const c us) :
    unwrapIdDefs find? (k + 1) x = x := by
  simp only [unwrapIdDefs]

theorem shiftFrom_getAppFn_not_const {p : Nat} {e : Expr}
    (h : ∀ c us, e.getAppFn ≠ .const c us) :
    ∀ c us, (shiftFrom p e).getAppFn ≠ .const c us := by
  intro c us hc
  rw [getAppFn_shiftFrom] at hc
  cases hf : e.getAppFn <;> rw [hf] at hc <;> simp only [shiftFrom, reduceCtorEq] at hc
  case const c' us' => exact h c' us' hf
  case fvar => split at hc <;> exact nomatch hc

theorem unwrapIdDefs_shiftFrom (find? : Name → Option ConstantInfo) {p : Nat} :
    ∀ (k : Nat) (e : Expr),
      unwrapIdDefs find? k (shiftFrom p e) = shiftFrom p (unwrapIdDefs find? k e) := by
  intro k
  induction k with
  | zero => intro e; rfl
  | succ k ih =>
    intro e
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hh⟩ := hc
      have hfn : (shiftFrom p e).getAppFn = .const c us := by
        rw [getAppFn_shiftFrom, hh]; rfl
      simp only [unwrapIdDefs, hfn, hh, getAppArgs_shiftFrom, List.length_map]
      cases find? c with
      | none => rfl
      | some ci =>
        cases ci <;> try rfl
        case defnInfo cv v hint =>
          dsimp only
          cases lamProj? 0 v with
          | none => rfl
          | some kj =>
            dsimp only
            split
            · rw [List.getD_map_shiftFrom, ih]
            · rfl
    · have hn : ∀ c us, e.getAppFn ≠ .const c us := fun c us h => hc ⟨c, us, h⟩
      rw [unwrapIdDefs_succ_of_not_const find? hn,
        unwrapIdDefs_succ_of_not_const find? (shiftFrom_getAppFn_not_const hn)]

theorem peelPisW_succ_eq (find? : Name → Option ConstantInfo) (n : Nat) (e : Expr) :
    peelPisW find? (n + 1) e =
      match unwrapIdDefs find? 4 e with
      | .forallE _ b => peelPisW find? n b
      | _ => none := by
  cases e with
  | forallE ty b =>
    rw [unwrapIdDefs_succ_of_not_const find? (by intro c us h; exact nomatch h)]
    rfl
  | _ => rfl

theorem peelPisW_shiftFrom (find? : Name → Option ConstantInfo) {p : Nat} :
    ∀ (n : Nat) (e : Expr),
      peelPisW find? n (shiftFrom p e) = (peelPisW find? n e).map (shiftFrom p) := by
  intro n
  induction n with
  | zero => intro e; simp [peelPisW, unwrapIdDefs_shiftFrom]
  | succ n ih =>
    intro e
    rw [peelPisW_succ_eq, peelPisW_succ_eq, unwrapIdDefs_shiftFrom]
    cases unwrapIdDefs find? 4 e with
    | forallE ty b => simp only [shiftFrom, ih]
    | fvar idx ty => by_cases hp : idx ≥ p <;> simp [shiftFrom, hp]
    | _ => rfl

theorem residualPW_map_shiftFrom {p : Nat} (o : Option Expr) :
    residualPW (o.map (shiftFrom p)) = residualPW o := by
  match o with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    case fvar => simp only [Option.map_some, shiftFrom]; split <;> rfl

theorem typeSortPWGo_shiftFrom (find? : Name → Option ConstantInfo) {p : Nat} :
    ∀ (T : Expr) (n : Nat),
      typeSortPWGo find? (shiftFrom p T) n = typeSortPWGo find? T n := by
  intro T
  induction T with
  | forallE _ _ _ ihb => intro n; cases n with | zero => exact ihb 0 | succ n => rfl
  | lam _ _ _ ihb => intro n; cases n with | zero => rfl | succ n => exact ihb n
  | letE _ _ _ _ _ ihb => intro n; exact ihb n
  | app _ _ ihf _ => intro n; exact ihf (n + 1)
  | fvar idx ty =>
    intro n
    simp only [shiftFrom]
    split <;> simp only [typeSortPWGo, peelPisW_shiftFrom, residualPW_map_shiftFrom]
  | _ => intro n; rfl

theorem typeSortPW_shiftFrom (find? : Name → Option ConstantInfo) {p : Nat}
    (T : Expr) :
    typeSortPW find? (shiftFrom p T) = typeSortPW find? T :=
  typeSortPWGo_shiftFrom find? T 0

theorem proofPW_shiftFrom (find? : Name → Option ConstantInfo) {p : Nat} :
    ∀ (a : Expr), proofPW find? (shiftFrom p a) = proofPW find? a := by
  intro a
  induction a with
  | lam ty b _ ihb => simp only [shiftFrom, proofPW, ihb]
  | letE ty v b _ _ ihb => simp only [shiftFrom, proofPW, ihb]
  | app f x ihf _ => simp only [shiftFrom, proofPW, ihf]
  | fvar idx ty =>
    simp only [shiftFrom]
    split <;> simp only [proofPW, typeSortPW_shiftFrom]
  | _ => rfl

/-! ## Inversions — what a reader's answer says about the term -/

theorem residualPW_some_inv {o : Option Expr} {pw : PropWhen}
    (h : residualPW o = some pw) :
    ∃ u, o = some (.sort u) ∧ pw = Level.zeronessOf u := by
  match o, h with
  | some (.sort u), h => exact ⟨u, rfl, (Option.some.inj h).symm⟩
  | none, h => exact nomatch h
  | some (.bvar _), h | some (.fvar _ _), h | some (.const _ _), h
  | some (.app _ _), h | some (.lam _ _), h | some (.forallE _ _), h
  | some (.letE _ _ _), h | some (.lit _), h | some (.proj _ _ _), h =>
    exact nomatch h

end ConLeche

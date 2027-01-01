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

theorem Expr.numArgs_shiftFrom {p : Nat} :
    ∀ (e : Expr), (shiftFrom p e).numArgs = e.numArgs := by
  intro e
  induction e <;> simp_all [shiftFrom, numArgs]
  case fvar => split <;> rfl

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

/-- What the reader knows of a binder, shifted. -/
@[expose] def BinderTy.shiftFrom (p : Nat) : BinderTy → BinderTy
  | .type T => .type (Expr.shiftFrom p T)
  | .struct S us => .struct S us

theorem residualLevels_map_shiftFrom {p : Nat} (S : Name) (tbl : ProjTable) (o : Option Expr) :
    residualLevels S tbl (o.map (shiftFrom p)) = residualLevels S tbl o := by
  cases o with
  | none => rfl
  | some e =>
    simp only [Option.map_some, residualLevels, getAppFn_shiftFrom, numArgs_shiftFrom]
    cases e.getAppFn <;> try rfl
    case fvar idx ty => by_cases hp : idx ≥ p <;> simp [shiftFrom, hp]

theorem structLevels_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (Γ : List BinderTy) :
    ∀ (e : Expr) (S : Name) (tbl : ProjTable) (n : Nat),
      structLevels find? findTable? (Γ.map (·.shiftFrom p)) (shiftFrom p e) S tbl n =
        structLevels find? findTable? Γ e S tbl n := by
  intro e
  induction e with
  | app f a ihf _ => intro S tbl n; simp only [shiftFrom, structLevels, ihf]
  | fvar idx ty =>
    intro S tbl n
    simp only [shiftFrom]
    split <;> simp only [structLevels, peelPisW_shiftFrom, residualLevels_map_shiftFrom]
  | bvar i =>
    intro S tbl n
    simp only [shiftFrom, structLevels, List.getElem?_map]
    cases Γ[i]? with
    | none => rfl
    | some b =>
      cases b <;> simp only [Option.map_some, BinderTy.shiftFrom, peelPisW_shiftFrom,
        residualLevels_map_shiftFrom]
  | proj S' i e ih => intro S tbl n; simp only [shiftFrom, structLevels, ih]
  | _ => intro S tbl n; rfl

theorem projPW_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (Γ : List BinderTy) (S : Name)
    (tbl : ProjTable) (e : Expr) (o : Option PropWhen) :
    projPW find? findTable? (Γ.map (·.shiftFrom p)) S tbl (shiftFrom p e) o =
      projPW find? findTable? Γ S tbl e o := by
  cases o with
  | none => rfl
  | some pw => simp only [projPW, structLevels_shiftFrom]

theorem headTypePW_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (Γ : List BinderTy) (h : Expr) (n : Nat) :
    headTypePW find? findTable? (Γ.map (·.shiftFrom p)) (shiftFrom p h) n =
      headTypePW find? findTable? Γ h n := by
  cases h <;> try rfl
  case fvar =>
    simp only [shiftFrom]
    split <;> simp only [headTypePW, peelPisW_shiftFrom, residualPW_map_shiftFrom]
  case bvar i =>
    simp only [shiftFrom, headTypePW, List.getElem?_map]
    cases Γ[i]? with
    | none => rfl
    | some b =>
      cases b <;> simp only [Option.map_some, BinderTy.shiftFrom, peelPisW_shiftFrom,
        residualPW_map_shiftFrom]
  case proj => simp only [shiftFrom, headTypePW, projPW_shiftFrom]

theorem typeSortPWGo_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} :
    ∀ (T : Expr) (Γ : List BinderTy) (n : Nat),
      typeSortPWGo find? findTable? (shiftFrom p T) (Γ.map (·.shiftFrom p)) n =
        typeSortPWGo find? findTable? T Γ n := by
  intro T
  induction T with
  | forallE A b _ ihb =>
    intro Γ n
    cases n with
    | zero => exact ihb (.type A :: Γ) 0
    | succ n => rfl
  | lam A b _ ihb =>
    intro Γ n
    cases n with
    | zero => rfl
    | succ n => exact ihb (.type A :: Γ) n
  | letE A v b _ _ ihb => intro Γ n; exact ihb (.type A :: Γ) n
  | app f a ihf _ => intro Γ n; exact ihf Γ (n + 1)
  | sort u => intro Γ n; rfl
  | fvar idx ty =>
    intro Γ n
    have h := headTypePW_shiftFrom find? findTable? (p := p) Γ (.fvar idx ty) n
    revert h
    simp only [shiftFrom]
    split <;> intro h <;> exact h
  | bvar i => intro Γ n; exact headTypePW_shiftFrom find? findTable? Γ (.bvar i) n
  | proj S i e _ => intro Γ n; exact headTypePW_shiftFrom find? findTable? Γ (.proj S i e) n
  | _ => intro Γ n; rfl

theorem typeSortPW_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (T : Expr) :
    typeSortPW find? findTable? (shiftFrom p T) = typeSortPW find? findTable? T :=
  typeSortPWGo_shiftFrom find? findTable? T [] 0

theorem headProofPW_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (Γ : List BinderTy) (h : Expr) :
    headProofPW find? findTable? (Γ.map (·.shiftFrom p)) (shiftFrom p h) =
      headProofPW find? findTable? Γ h := by
  cases h <;> try rfl
  case fvar =>
    simp only [shiftFrom]
    split <;> simp only [headProofPW, typeSortPW_shiftFrom]
  case bvar i =>
    simp only [shiftFrom, headProofPW, List.getElem?_map, ← List.map_drop]
    cases Γ[i]? with
    | none => rfl
    | some b =>
      cases b with
      | type T => exact typeSortPWGo_shiftFrom find? findTable? T (Γ.drop (i + 1)) 0
      | struct S us => rfl
  case proj => simp only [shiftFrom, headProofPW, projPW_shiftFrom]

theorem proofPWGo_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} :
    ∀ (a : Expr) (Γ : List BinderTy),
      proofPWGo find? findTable? (shiftFrom p a) (Γ.map (·.shiftFrom p)) =
        proofPWGo find? findTable? a Γ := by
  intro a
  induction a with
  | lam A b _ ihb => intro Γ; exact ihb (.type A :: Γ)
  | letE A v b _ _ ihb => intro Γ; exact ihb (.type A :: Γ)
  | app f x ihf _ => intro Γ; exact ihf Γ
  | fvar idx ty =>
    intro Γ
    have h := headProofPW_shiftFrom find? findTable? (p := p) Γ (.fvar idx ty)
    revert h
    simp only [shiftFrom]
    split <;> intro h <;> exact h
  | bvar i => intro Γ; exact headProofPW_shiftFrom find? findTable? Γ (.bvar i)
  | proj S i e _ => intro Γ; exact headProofPW_shiftFrom find? findTable? Γ (.proj S i e)
  | _ => intro Γ; rfl

theorem proofPW_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (a : Expr) :
    proofPW find? findTable? (shiftFrom p a) = proofPW find? findTable? a :=
  proofPWGo_shiftFrom find? findTable? a []

theorem notProofFast_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat}
    (a : Expr) :
    notProofFast find? findTable? (shiftFrom p a) = notProofFast find? findTable? a := by
  simp only [notProofFast, proofPW_shiftFrom]

theorem isProofFast_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat}
    (a : Expr) :
    isProofFast find? findTable? (shiftFrom p a) = isProofFast find? findTable? a := by
  simp only [isProofFast, proofPW_shiftFrom]

theorem headQuery_levelsOf {find? : Name → Option ConstantInfo}
    {findTable? : Name → Option ProjTable} {h e : Expr} {S : Name} {tbl : ProjTable}
    {pw : PropWhen} (hq : headQuery find? findTable? h = some (.levelsOf e S tbl pw)) :
    ∃ i, h = .proj S i e := by
  cases h with
  | const c us =>
    simp only [headQuery] at hq
    repeat' split at hq
    all_goals exact nomatch hq
  | proj S' i e' =>
    simp only [headQuery] at hq
    repeat' split at hq
    all_goals simp only [reduceCtorEq, Option.map_eq_some_iff, HeadQuery.levelsOf.injEq] at hq
    obtain ⟨_, _, rfl, rfl, -, -⟩ := hq
    exact ⟨i, rfl⟩
  | _ => exact nomatch hq

theorem proofHead_WScoped {d : Nat} : ∀ {a : Expr}, WScoped d a → WScoped d (proofHead a)
  | .lam _ b, h => by simp only [WScoped] at h; exact proofHead_WScoped (a := b) h.2
  | .letE _ _ b, h => by simp only [WScoped] at h; exact proofHead_WScoped (a := b) h.2.2
  | .app f _, h => by simp only [WScoped] at h; exact proofHead_WScoped (a := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .forallE _ _, h | .lit _, h
  | .proj _ _ _, h => h

/-- The subject asked about is scoped as the term is. -/
theorem headQuery_WScoped {find? : Name → Option ConstantInfo}
    {findTable? : Name → Option ProjTable} {a e : Expr} {S : Name} {tbl : ProjTable}
    {pw : PropWhen} {d : Nat}
    (hq : headQuery find? findTable? (proofHead a) = some (.levelsOf e S tbl pw))
    (ha : WScoped d a) : WScoped d e := by
  obtain ⟨i, hi⟩ := headQuery_levelsOf hq
  have h := proofHead_WScoped ha
  rw [hi] at h
  simpa only [WScoped] using h

theorem proofHead_shiftFrom {p : Nat} : ∀ (a : Expr),
    proofHead (shiftFrom p a) = shiftFrom p (proofHead a)
  | .lam _ b => by simpa only [shiftFrom, proofHead] using proofHead_shiftFrom b
  | .letE _ _ b => by simpa only [shiftFrom, proofHead] using proofHead_shiftFrom b
  | .app f _ => by simpa only [shiftFrom, proofHead] using proofHead_shiftFrom f
  | .fvar _ _ => by simp only [shiftFrom, proofHead]; split <;> rfl
  | .bvar _ | .sort _ | .const _ _ | .forallE _ _ | .lit _ | .proj _ _ _ => rfl

/-- What is missing at a head, shifted: the subject is, a stored type is closed. -/
@[expose] def HeadQuery.shiftFrom (p : Nat) : HeadQuery → HeadQuery
  | .sortOf cv us => .sortOf cv us
  | .levelsOf e S tbl pw => .levelsOf (Expr.shiftFrom p e) S tbl pw

theorem headQuery_shiftFrom (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {p : Nat} (h : Expr) :
    headQuery find? findTable? (shiftFrom p h) =
      (headQuery find? findTable? h).map (·.shiftFrom p) := by
  cases h with
  | fvar => simp only [shiftFrom]; split <;> rfl
  | const c us =>
    simp only [shiftFrom, headQuery]
    repeat' split
    all_goals rfl
  | proj S i e =>
    simp only [shiftFrom, headQuery, looseBVarsBounded_shiftFrom]
    repeat' split
    all_goals first | rfl | (cases fieldSortPW find? findTable? S _ i <;> rfl)
  | _ => rfl

/-! ## Inversions — what a reader's answer says about the term

The "yes" arm's justification (`prf_of_isProofFast`,
`ConLeche/Model/Rules/DefEqSoundKit.lean`) consumes
the readers through these. -/

theorem Expr.numArgs_eq_length : ∀ (e : Expr), e.numArgs = e.getAppArgs.length := by
  intro e
  induction e <;> simp_all [numArgs, getAppArgs]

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

theorem isProofFast_inv (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {a : Expr}
    (h : isProofFast find? findTable? a = true) :
    ∃ pw, proofPW find? findTable? a = some pw ∧ pw.isProp = true := by
  unfold isProofFast at h
  cases hp : proofPW find? findTable? a with
  | none => rw [hp] at h; exact nomatch h
  | some pw => rw [hp] at h; exact ⟨pw, rfl, h⟩

@[simp] theorem PropWhen.isProp_never : PropWhen.isProp .never = false := by rfl

end ConLeche

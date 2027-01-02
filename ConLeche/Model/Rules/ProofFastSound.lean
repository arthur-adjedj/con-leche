module

public import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.CertsSound
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.PropRead
import ConLeche.Verify.PropWhen

public section

/-!
# The head-symbol readers over `eval` (task NOTERM, wave B)

`proofPW` (`Kernel/PropRead.lean`) answers "a proof" off head symbols and stored types;
such a term is the point (`proof_sound`).  `typeSortPW` answers "a proposition"; its
value is a truth value (`typeSort_sound`), and the io claim at it is the point (`typeSort_pt`).

The readers instantiate nothing, and neither do the proofs: a term is read at any values of its
enclosing binders at which it is graded.  A member of a telescope applied to a spine is in the
residual, read under the spine's values (`peel_sound`), so a type former's application is in its
peeled sort.

**The identity wrappers** (`unwrapIdDefs`) are no δ-step and β-steps: the checker does not
test the wrapper's level count there, so it is read on values — the wrapper's model value is
its stored value at any level values (`EnvModel.defn`), a λ-telescope projecting one of its
arguments, which its applications are (`appList_lams`).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo BVarIdx push ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-! ## λ-telescopes projecting an argument -/

/-- `m` nested λs around a body. -/
inductive IsLams : Nat → Expr → Expr → Prop where
  | zero {e : Expr} : IsLams 0 e e
  | succ {m : Nat} {t b body : Expr} :
      IsLams m b body → IsLams (m + 1) (.lam t b) body

theorem isLams_of_lamProj? :
    ∀ {k₀ : Nat} {e : Expr} {k j : Nat}, ConLeche.lamProj? k₀ e = some (k, j) →
      ∃ n, k = k₀ + n ∧ IsLams n e (.bvar j) ∧ j < k
  | k₀, .lam t b, k, j, h => by
    obtain ⟨n, hk, hl, hj⟩ := isLams_of_lamProj? (k₀ := k₀ + 1) (e := b) h
    exact ⟨n + 1, by omega, .succ hl, hj⟩
  | k₀, .bvar i, k, j, h => by
    simp only [ConLeche.lamProj?] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0, rfl, .zero, by assumption⟩
    · exact nomatch h
  | _, .fvar _ _, _, _, h | _, .sort _, _, _, h | _, .const _ _, _, _, h
  | _, .app _ _, _, _, h | _, .forallE _ _, _, _, h | _, .letE _ _ _, _, _, h
  | _, .lit _, _, _, h | _, .proj _ _ _, _, _, h => nomatch h

/-- **A λ-telescope applied to as many values**, applicable and not the point, is its body
under the values. -/
theorem appList_lams {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} :
    ∀ {n : Nat} {v body : Expr}, IsLams n v body → ∀ (ρ : BVarIdx → V) (xs : List V),
      xs.length = n → SpineOk (eval M ψ σ ρ v) xs → appList (eval M ψ σ ρ v) xs ≠ pt →
      appList (eval M ψ σ ρ v) xs = eval M ψ σ (pushList xs ρ) body
  | _, _, _, .zero, ρ, xs, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]; rfl
  | _, _, _, .succ (t := t) (b := b) hl, ρ, xs, hlen, hsp, hne => by
    cases xs with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      obtain ⟨hap, hsp'⟩ := hsp
      rw [appList_cons] at hne ⊢
      have hxne : SetTheory.app (eval M ψ σ ρ (.lam t b)) x ≠ pt :=
        fun h => hne (by rw [h, appList_pt])
      have hlne : eval M ψ σ ρ (.lam t b) ≠ pt := fun h => hxne (by rw [h, app_pt])
      rw [eval_lam] at hlne hxne hap hsp' hne ⊢
      rw [lamV_eq_graph hlne] at hap hxne hsp' hne ⊢
      have hx := (appliesTo_graph.mp hap).2
      rw [app_graph hx] at hne hsp' ⊢
      exact appList_lams hl (push x ρ) xs (by simpa using hlen) hsp' hne

/-- A pushed list read below its length. -/
theorem pushList_lt : ∀ (xs : List V) (ρ : BVarIdx → V) (j : Nat), j < xs.length →
    pushList xs ρ j = xs.getD (xs.length - 1 - j) empty
  | [], _, _, h => absurd h (by simp)
  | x :: xs, ρ, j, h => by
    show pushList xs (push x ρ) j = _
    by_cases hj : j < xs.length
    · rw [pushList_lt xs (push x ρ) j hj]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show xs.length - j = (xs.length - 1 - j) + 1 by omega, List.getD_cons_succ]
    · have hj' : j = xs.length := by simp at h; omega
      subst hj'
      have hpl : ∀ (ys : List V) (ρ' : BVarIdx → V) (i : Nat),
          pushList ys ρ' (ys.length + i) = ρ' i := by
        intro ys; induction ys with
        | nil => intro _ i; simp [pushList]
        | cons y ys ih =>
          intro ρ' i
          show pushList ys (push y ρ') (ys.length + 1 + i) = ρ' i
          rw [Nat.add_assoc, Nat.add_comm 1 i, ih]
          rfl
      have h0 := hpl xs (push x ρ) 0
      rw [Nat.add_zero] at h0
      rw [h0]
      simp [push]

/-- **An identity wrapper's unfolding keeps the value** (`EnvModel.defn` at any level values;
`appList_lams`). -/
theorem unwrapIdDefs_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} {ρ : BVarIdx → V} :
    ∀ (fuel : Nat) {e : Expr}, WellDenoted m.M φ σ ρ e → eval m.M φ σ ρ e ≠ pt →
      WellDenoted m.M φ σ ρ (ConLeche.unwrapIdDefs env.find? fuel e) ∧
        eval m.M φ σ ρ (ConLeche.unwrapIdDefs env.find? fuel e) = eval m.M φ σ ρ e := by
  intro fuel
  induction fuel with
  | zero => intro e hg _; exact ⟨hg, rfl⟩
  | succ fuel ih =>
    intro e hg hne
    simp only [ConLeche.unwrapIdDefs]
    split
    case h_2 => exact ⟨hg, rfl⟩
    rename_i c us hfn
    split
    case h_2 => exact ⟨hg, rfl⟩
    rename_i cv v hint hfc
    split
    case h_2 => exact ⟨hg, rfl⟩
    rename_i k j hlp
    split
    case isFalse => exact ⟨hg, rfl⟩
    rename_i hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlen
    obtain ⟨n, hn, hl, hj⟩ := isLams_of_lamProj? hlp
    simp only [Nat.zero_add] at hn
    subst hn
    have hi : k - 1 - j < e.getAppArgs.length := by omega
    have hmem : e.getAppArgs.getD (k - 1 - j) e ∈ e.getAppArgs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have he : e = Expr.mkAppN (.const c us) e.getAppArgs := by
      rw [← hfn]; exact (ConLeche.Expr.mkAppN_getApp e).symm
    have hev : eval m.M φ σ ρ e =
        appList (m.M c (lv φ us)) (e.getAppArgs.map (eval m.M φ σ ρ)) := by
      have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ (.const c us) e.getAppArgs
      rw [← he, eval_const] at h; exact h
    have hg' := hg
    rw [he, WD_mkAppN_iff] at hg'
    obtain ⟨-, hwargs, hsp⟩ := hg'
    rw [eval_const] at hsp
    obtain ⟨hMv, -⟩ := m.defn c cv v hint hfc (lv φ us)
    obtain ⟨hnfv, -, -, hbv⟩ := (m.wf.consts _ (ConLeche.Env.find?_mem hfc)).2.2.2.2.1 cv v hint rfl
    have hMv' : m.M c (lv φ us) = eval m.M (Level.assign cv.levelParams (lv φ us)) σ ρ v := by
      rw [hMv, eval_fvar_irrel hnfv σ₀ σ, eval_closed hbv ρ₀ ρ]
    rw [hMv'] at hsp
    have hne' := hne
    rw [hev, hMv'] at hne'
    have hres := appList_lams hl ρ _ (by rw [List.length_map]; exact hlen.2) hsp hne'
    have harg : eval m.M φ σ ρ (e.getAppArgs.getD (k - 1 - j) e) = eval m.M φ σ ρ e := by
      rw [hev, hMv', hres, eval_bvar, pushList_lt _ _ _ (by rw [List.length_map]; omega),
        List.length_map, hlen.2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
    obtain ⟨h1, h2⟩ := ih (hwargs _ hmem) (by rw [harg]; exact hne)
    exact ⟨h1, h2.trans harg⟩

/-! ## Telescopes -/

/-- **A member of a telescope applied to a spine is in the residual**, read under the spine's
values: the application is not the point, so every prefix of the spine is a graph whose
domain is the binder's. -/
theorem peel_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} {R : Expr} :
    ∀ (xs : List V) {Ty : Expr} {ρ : BVarIdx → V} {Hv : V},
      WellDenotedTy m.M φ σ ρ Ty → Hv ∈ˢ eval m.M φ σ ρ Ty →
      SpineOk Hv xs → appList Hv xs ≠ pt →
      ConLeche.peelPisW env.find? xs.length Ty = some R →
      WellDenotedTy m.M φ σ (pushList xs ρ) R ∧
        appList Hv xs ∈ˢ eval m.M φ σ (pushList xs ρ) R
  | [], Ty, ρ, Hv, hT, hmem, _, _, hp => by
    obtain rfl := Option.some.inj hp
    obtain ⟨h1, h2⟩ := unwrapIdDefs_sound m 4 hT.1 hT.2.ne_pt
    simp only [pushList, appList_nil]
    exact ⟨⟨h1, h2 ▸ hT.2⟩, h2 ▸ hmem⟩
  | x :: xs, Ty, ρ, Hv, hT, hmem, hsp, hne, hp => by
    rw [List.length_cons, ConLeche.peelPisW_succ_eq] at hp
    obtain ⟨h1, h2⟩ := unwrapIdDefs_sound m 4 hT.1 hT.2.ne_pt
    rw [← h2] at hmem
    revert hp h1 hmem
    cases ConLeche.unwrapIdDefs env.find? 4 Ty with
    | forallE A B =>
      intro hmem hp h1
      rw [eval_forallE] at hmem
      obtain ⟨hap, hsp'⟩ := hsp
      rw [appList_cons] at hne
      have hHne : Hv ≠ pt := fun h0 => hne (by rw [h0, app_pt, appList_pt])
      have hxA := hap.mem (mem_piSet_of_mem_piV hmem hHne)
      exact peel_sound m xs ((WD_forallE_hoist h1).2 x hxA) (app_mem_piV hmem hxA) hsp' hne hp
    | _ => intro _ hp _; exact nomatch hp

/-- **A residual whose sort is zero at the levels is a truth value.** -/
theorem residual_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} {xs : List V} {Ty : Expr}
    {ρ : BVarIdx → V} {Hv : V} {pw : ConLeche.PropWhen}
    (hT : WellDenotedTy m.M φ σ ρ Ty) (hmem : Hv ∈ˢ eval m.M φ σ ρ Ty)
    (hsp : SpineOk Hv xs) (hne : appList Hv xs ≠ pt)
    (hp : ConLeche.residualPW (ConLeche.peelPisW env.find? xs.length Ty) = some pw)
    (hh : pw.holds φ = true) : appList Hv xs ∈ˢ (univ 0 : V) := by
  obtain ⟨u, hu, rfl⟩ := ConLeche.residualPW_some_inv hp
  have h := (peel_sound m xs hT hmem hsp hne hu).2
  rw [ConLeche.PropWhen.zeronessOf_sound] at hh
  rwa [eval_sort, beq_iff_eq.mp hh] at h

/-! ## Stored types at a use's levels -/

/-- A stored constant's type, at the valuation of a use's levels. -/
theorem const_subst {env : Env} (m : EnvModel V env) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) {us : List Level}
    (hus : us.length = ci.toConstantVal.levelParams.length) (σ : Nat → V) (ρ : BVarIdx → V) :
    WellDenotedTy m.M (Level.substFn φ ci.toConstantVal.levelParams us) σ ρ
        ci.toConstantVal.type ∧
      m.M n (lv φ us) ∈ˢ eval m.M (Level.substFn φ ci.toConstantVal.levelParams us) σ ρ
        ci.toConstantVal.type := by
  have h := m.const_at hf hus φ σ ρ
  rw [WellDenotedTy, WD_instLevels, eval_instLevels, eval_const] at h
  exact h

/-! ## The type reader -/

/-- **A type whose sort reads zero at the levels is a truth value**, applied to a spine. -/
theorem typeSort_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} :
    ∀ (T : Expr) {ρ : BVarIdx → V} (xs : List V)
      {pw : ConLeche.PropWhen},
      FvarsOk m.M φ σ T → WellDenoted m.M φ σ ρ T → SpineOk (eval m.M φ σ ρ T) xs →
      appList (eval m.M φ σ ρ T) xs ≠ pt →
      ConLeche.typeSortPWGo env.find? T xs.length = some pw →
      pw.holds φ = true → appList (eval m.M φ σ ρ T) xs ∈ˢ (univ 0 : V) := by
  intro T
  induction T with
  | forallE A B _ ihB =>
    intro ρ xs pw hσ hw hsp hne h hh
    cases xs with
    | cons x xs => exact nomatch h
    | nil =>
      obtain ⟨hA, hB⟩ := WD_forallE_hoist hw
      rw [appList_nil, eval_forallE, univ_zero]
      refine piV_mem_univZero_of fun x hx => ?_
      rw [← univ_zero]
      exact ihB [] (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) (hB x hx).1 trivial
        (hB x hx).2.ne_pt h hh
  | lam A B _ ihB =>
    intro ρ xs pw hσ hw hsp hne h hh
    cases xs with
    | nil => exact nomatch h
    | cons x xs =>
      rw [WD_lam] at hw
      obtain ⟨hap, hsp'⟩ := hsp
      rw [appList_cons] at hne ⊢
      have hxne : SetTheory.app (eval m.M φ σ ρ (.lam A B)) x ≠ pt :=
        fun h => hne (by rw [h, appList_pt])
      have hlne : eval m.M φ σ ρ (.lam A B) ≠ pt := fun h => hxne (by rw [h, app_pt])
      rw [eval_lam] at hlne hxne hap hsp' hne ⊢
      rw [lamV_eq_graph hlne] at hap hxne hsp' hne ⊢
      have hx := (appliesTo_graph.mp hap).2
      rw [app_graph hx] at hne hsp' ⊢
      exact ihB xs (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        (hw.2.2 x hx) hsp' hne h hh
  | letE A v B _ _ ihB =>
    intro ρ xs pw hσ hw hsp hne h hh
    rw [WD_letE] at hw
    exact ihB xs (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hw.2 hsp hne h hh
  | app f a ihf _ =>
    intro ρ xs pw hσ hw hsp hne h hh
    rw [WD_app] at hw
    exact ihf (eval m.M φ σ ρ a :: xs) (hσ.of_subset LeavesSub.app_fn) hw.1 ⟨hw.2.2, hsp⟩
      hne h hh
  | sort u =>
    intro ρ xs pw _ _ _ _ h hh
    obtain rfl := Option.some.inj h
    simp at hh
  | const c vs =>
    intro ρ xs pw _ _ hsp hne h hh
    simp only [ConLeche.typeSortPWGo] at h
    split at h
    case h_2 => exact nomatch h
    rename_i ci hf
    split at h
    case isFalse => exact nomatch h
    rename_i hlen
    obtain ⟨pw', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Level.holds_substPW] at hh
    obtain ⟨hT, hm⟩ := const_subst (φ := φ) m hf hlen σ ρ
    exact residual_sound m hT hm hsp hne h' hh
  | fvar k ty =>
    intro ρ xs pw hσ _ hsp hne h hh
    obtain ⟨hm, hT⟩ := hσ (k, ty) (by simp [Expr.fvarLeaves])
    exact residual_sound m hT hm hsp hne h hh
  | _ => intro ρ xs pw _ _ _ _ h _; exact nomatch h

/-- A graded type whose sort reads zero at the levels is a truth value. -/
theorem typeSort_mem {env : Env} (m : EnvModel V env) {σ : Nat → V} {T : Expr}
    {ρ : BVarIdx → V} {pw : ConLeche.PropWhen}
    (hσ : FvarsOk m.M φ σ T) (hT : WellDenotedTy m.M φ σ ρ T)
    (h : ConLeche.typeSortPW env.find? T = some pw)
    (hh : pw.holds φ = true) : eval m.M φ σ ρ T ∈ˢ (univ 0 : V) :=
  typeSort_sound m T [] hσ hT.1 trivial hT.2.ne_pt h hh

/-- The io claim at a type whose sort reads zero is the point, its hereditary half included:
a ∀'s body's sort reads alike. -/
theorem typeSort_pt {env : Env} (m : EnvModel V env) {σ : Nat → V} {pw : ConLeche.PropWhen}
    (hh : pw.holds φ = true) :
    ∀ (T : Expr) {ρ : BVarIdx → V} {v : V}, FvarsOk m.M φ σ T →
      ConLeche.typeSortPW env.find? T = some pw →
      IORel m.M φ σ ρ T v → v = pt := by
  intro T
  induction T with
  | forallE A B _ ihB =>
    intro ρ v hσ h hv
    rcases hv with hv | hv | hv
    · exact hv
    · exact mem_univ_zero (typeSort_mem m hσ hv.1 h hh) hv.2
    · rw [IOHered_forallE] at hv
      obtain ⟨-, -, ⟨x, hx, hne⟩, hall⟩ := hv
      exact absurd (ihB (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) h (hall x hx)) hne
  | _ =>
    intro ρ v hσ h hv
    rcases hv.of_not_forallE (fun _ _ h => nomatch h) with hv | hv
    · exact hv
    · exact mem_univ_zero (typeSort_mem m hσ hv.1 h hh) hv.2

/-! ## The proof reader -/

/-- **A term whose type's sort reads zero at the levels is the point**, through its λs,
`let`s and applications to its head. -/
theorem proof_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} :
    ∀ (e : Expr) {ρ : BVarIdx → V} {pw : ConLeche.PropWhen},
      FvarsOk m.M φ σ e → WellDenoted m.M φ σ ρ e →
      ConLeche.proofPW env.find? e = some pw →
      pw.holds φ = true → eval m.M φ σ ρ e = pt := by
  intro e
  induction e with
  | lam A b _ ihb =>
    intro ρ pw hσ hw h hh
    rw [WD_lam] at hw
    rw [eval_lam]
    exact lamV_eq_pt fun x hx =>
      ihb (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) (hw.2.2 x hx) h hh
  | letE A v b _ _ ihb =>
    intro ρ pw hσ hw h hh
    rw [WD_letE] at hw
    exact ihb (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hw.2 h hh
  | app f a ihf _ =>
    intro ρ pw hσ hw h hh
    rw [WD_app] at hw
    rw [eval_app, ihf (hσ.of_subset LeavesSub.app_fn) hw.1 h hh, app_pt]
  | const c vs =>
    intro ρ pw _ _ h hh
    simp only [ConLeche.proofPW] at h
    split at h
    case h_2 => exact nomatch h
    rename_i ci hf
    split at h
    case isFalse => exact nomatch h
    rename_i hlen
    obtain ⟨pw', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Level.holds_substPW] at hh
    obtain ⟨hT, hm⟩ := const_subst (φ := φ) m hf hlen σ ρ
    have hnT := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).1
    exact mem_univ_zero (typeSort_mem m
      (FvarsOk.of_nil (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnT)) hT h' hh) hm
  | fvar k ty =>
    intro ρ pw hσ _ h hh
    obtain ⟨hm, hT⟩ := hσ (k, ty) (by simp [Expr.fvarLeaves])
    exact mem_univ_zero (typeSort_mem m
      (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hT h hh) hm
  | sort _ | forallE _ _ | lit _ =>
    intro ρ pw _ _ h hh
    obtain rfl := Option.some.inj h
    simp at hh
  | bvar _ | proj _ _ _ => intro ρ pw _ _ h _; exact nomatch h

/-! ## The two "yes" answers -/

/-- The kernel's "definitely `Prop`" test on a datum holds at every valuation. -/
theorem holds_of_isProp {pw : ConLeche.PropWhen} (h : pw.isProp = true) (φ : Name → Nat) :
    pw.holds φ = true := by
  match pw, h with
  | .ifAllZero [], _ => rfl

/-- **A term whose stored data say "proof" is the point.** -/
theorem ProofTm.fast_sound {env : Env} (m : EnvModel V env) {d : Nat} {a : Expr}
    {pw : ConLeche.PropWhen} (h : ConLeche.proofPW env.find? a = some pw)
    (hp : pw.isProp = true) : ProofPt m.M φ d a :=
  fun _ _ hσ hw => proof_sound m a hσ hw h (holds_of_isProp hp φ)

/-- **A type whose stored data say "proposition" has the io claim of one.** -/
theorem PropTy.fast_sound {env : Env} (m : EnvModel V env) {d : Nat} {T : Expr}
    {pw : ConLeche.PropWhen} (h : ConLeche.typeSortPW env.find? T = some pw)
    (hp : pw.isProp = true) : PropPt m.M φ d T :=
  fun _ _ _ hσ hv => typeSort_pt m (holds_of_isProp hp φ) T hσ h hv

end ConLeche.Model.Rules

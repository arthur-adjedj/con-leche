module

public import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.CertsSound
import ConLeche.Model.Rules.InferSoundG
import ConLeche.Rules.Rigid
import ConLeche.Semantics.EvalLift
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.PropRead
import ConLeche.Verify.PropWhen

public section

/-!
# The head-symbol readers over `eval` (task NOTERM, wave B)

`isProofFast` (`Kernel/PropRead.lean`) answers "a proof" off head symbols and stored types;
such a term is the point (`prf_of_isProofFast`).  `isPropFast` answers "a proposition"; its
value is a truth value, and the io claim at it is the point (`propPt_of_isPropFast`).

The readers instantiate nothing, and neither do the proofs: a term is read at the values of
its enclosing binders, which are in the types the readers have of them (`BindersOk`).  The
facts, each at an applied subject:

* `peel_sound`: a member of a telescope applied to a spine is in the residual, read under the
  spine's values (so a type former's application is in its peeled sort);
* `structLevels_sound`: the subject is the point or in the structure at the levels read
  (`InStruct`);
* `field_sound`: a subject in a structure, not the point, projects into the field's stored
  type, whose binders are then in their types;
* `proj_eq_pt`: where that type reads as a proposition, the projection is the point;
* `typeSort_sound`, `proof_sound`: the two walks.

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

theorem lv_map_subst (ks : List Name) (us vs : List Level) :
    lv φ (vs.map (Level.subst ks us)) = lv (Level.substFn φ ks us) vs := by
  simp only [lv, List.map_map]
  exact List.map_congr_left fun l _ => Level.eval_subst φ ks us l

/-- The level `n`. -/
def levelOfNat : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (levelOfNat n)

theorem lv_levelOfNat (vals : List Nat) : lv φ (vals.map levelOfNat) = vals := by
  have h : ∀ n, Level.eval φ (levelOfNat n) = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [levelOfNat, Level.eval, ih]
  simp only [lv, List.map_map]
  exact (List.map_congr_left fun n _ => h n).trans (List.map_id _)

/-- A substitution is read through the positional assignment of its levels' values. -/
theorem substFn_congr_assign : ∀ {ps : List Name} {us us' : List Level},
    us.length = ps.length → us'.length = ps.length →
    (∀ p ∈ ps, Level.assign ps (lv φ us) p = Level.assign ps (lv φ us') p) →
    Level.substFn φ ps us = Level.substFn φ ps us' := by
  intro ps us us' h h' ha
  funext p
  by_cases hp : p ∈ ps
  · rw [← assign_map_eval φ ps us h p hp, ← assign_map_eval φ ps us' h' p hp]; exact ha p hp
  · have hout : ∀ {ps : List Name} (us : List Level), p ∉ ps → Level.substFn φ ps us p = φ p := by
      intro ps
      induction ps with
      | nil => intro us _; simp [Level.substFn]
      | cons q ps ih =>
        intro us hp
        cases us with
        | nil => simp [Level.substFn]
        | cons u us =>
          simp only [List.mem_cons, not_or] at hp
          simp only [Level.substFn, Ne.symm hp.1, ↓reduceIte]
          exact ih us hp.2
    rw [hout us hp, hout us' hp]

/-! ## Members of a structure, and the binders -/

/-- **A value in the structure `S`** at the levels `us`: the point, or a member of the family
at some parameters and at level values that assign `S`'s level parameters what `us` does. -/
@[expose] def InStruct {env : Env} (m : EnvModel V env) (φ : Name → Nat) (S : Name)
    (tbl : ConLeche.ProjTable) (us : List Level) (v : V) : Prop :=
  us.length = tbl.levelParams.length ∧
  (v = pt ∨ ∃ (vals : List Nat) (vs : List V), vals.length = tbl.levelParams.length ∧
    (∀ p ∈ tbl.levelParams,
      Level.assign tbl.levelParams vals p = Level.assign tbl.levelParams (lv φ us) p) ∧
    vs.length = tbl.numParams ∧ SpineOk (m.M S vals) vs ∧ appList (m.M S vals) vs ≠ pt ∧
    v ∈ˢ appList (m.M S vals) vs)

/-- A binder's value is what the reader knows of it. -/
@[expose] def BinderOk {env : Env} (m : EnvModel V env) (φ : Name → Nat) (σ : Nat → V)
    (ρ : BVarIdx → V) : ConLeche.BinderTy → V → Prop
  | .type T, x => FvarsOk m.M φ σ T ∧ WellDenotedTy m.M φ σ ρ T ∧ x ∈ˢ eval m.M φ σ ρ T
  | .struct S us, x => ∀ tbl, env.findTable? S = some tbl → InStruct m φ S tbl us x

/-- **The enclosing binders' values are in the types the reader has of them.** -/
inductive BindersOk {env : Env} (m : EnvModel V env) (φ : Name → Nat) (σ : Nat → V) :
    List ConLeche.BinderTy → (BVarIdx → V) → Prop where
  | nil {ρ : BVarIdx → V} : BindersOk m φ σ [] ρ
  | cons {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {b : ConLeche.BinderTy} {x : V} :
      BindersOk m φ σ Γ ρ → BinderOk m φ σ ρ b x → BindersOk m φ σ (b :: Γ) (push x ρ)

/-- A binder declared at a type holding its value. -/
theorem BindersOk.type {env : Env} {m : EnvModel V env} {σ : Nat → V}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {T : Expr} {x : V} (h : BindersOk m φ σ Γ ρ)
    (hσ : FvarsOk m.M φ σ T) (hT : WellDenotedTy m.M φ σ ρ T) (hx : x ∈ˢ eval m.M φ σ ρ T) :
    BindersOk m φ σ (.type T :: Γ) (push x ρ) := .cons h ⟨hσ, hT, hx⟩

theorem BindersOk.get {env : Env} {m : EnvModel V env} {σ : Nat → V} :
    ∀ {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V}, BindersOk m φ σ Γ ρ →
      ∀ {i : Nat} {b : ConLeche.BinderTy}, Γ[i]? = some b →
        ∃ ρ', BindersOk m φ σ (Γ.drop (i + 1)) ρ' ∧ BinderOk m φ σ ρ' b (ρ i)
  | _, _, .cons (ρ := ρ) h hb, 0, _, hi => by
    obtain rfl := Option.some.inj hi
    exact ⟨ρ, h, hb⟩
  | _, _, .cons h _, i + 1, _, hi => h.get hi

/-- The binders of a telescope, at a spine a member of it is applied to. -/
theorem piBinders_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} :
    ∀ (xs : List V) {Ty : Expr} {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {Hv : V},
      BindersOk m φ σ Γ ρ → FvarsOk m.M φ σ Ty → WellDenotedTy m.M φ σ ρ Ty →
      Hv ∈ˢ eval m.M φ σ ρ Ty → SpineOk Hv xs → appList Hv xs ≠ pt →
      BindersOk m φ σ (ConLeche.piBinders xs.length Ty Γ) (pushList xs ρ)
  | [], Ty, Γ, ρ, Hv, hΓ, _, _, _, _, _ => by
    simpa only [List.length_nil, ConLeche.piBinders, pushList] using hΓ
  | x :: xs, Ty, Γ, ρ, Hv, hΓ, hσ, hT, hmem, hsp, hne => by
    cases Ty with
    | forallE A B =>
      rw [eval_forallE] at hmem
      obtain ⟨hap, hsp'⟩ := hsp
      rw [appList_cons] at hne
      have hHne : Hv ≠ pt := fun h0 => hne (by rw [h0, app_pt, appList_pt])
      have hxA := hap.mem (mem_piSet_of_mem_piV hmem hHne)
      obtain ⟨hA, hB⟩ := WD_forallE_hoist hT.1
      exact piBinders_sound m xs
        (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hA hxA)
        (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) (hB x hxA)
        (app_mem_piV hmem hxA) hsp' hne
    | _ => simp only [List.length_cons, ConLeche.piBinders]; exact .nil

/-- **A subject in a structure, not the point, projects into the field's stored type** (the
tower law's typing clause), read at the structure's parameters and the subject, which are in
the types the reader has of them (`fieldBinders`). -/
theorem field_sound {env : Env} (m : EnvModel V env) {S : Name} {tbl : ConLeche.ProjTable}
    {us : List Level} {v : V} {i : Nat} (ht : env.findTable? S = some tbl)
    (hi : i < tbl.numFields) (h : InStruct m φ S tbl us v) (hv : v ≠ pt) :
    ∃ ρ, BindersOk m (Level.substFn φ tbl.levelParams us) σ₀
        (ConLeche.fieldBinders env.find? S tbl) ρ ∧
      FvarsOk m.M (Level.substFn φ tbl.levelParams us) σ₀ (tbl.entry i).body ∧
      WellDenotedTy m.M (Level.substFn φ tbl.levelParams us) σ₀ ρ (tbl.entry i).body ∧
      ConLeche.field (i + 1) v ∈ˢ
        eval m.M (Level.substFn φ tbl.levelParams us) σ₀ ρ (tbl.entry i).body := by
  obtain ⟨hus, h | ⟨vals, vs, hvals, hass, hvs, hsp, hne, hmem⟩⟩ := h
  · exact absurd h hv
  have hent := ConLeche.Env.findProj?_of_table ht hi
  obtain ⟨-, -, -, ⟨cvT, capsT, hfT, hlpsT⟩, cvC, cT, hfC, hlpsC, hlaw⟩ :=
    (m.laws.tower_ok φ).entry S i _ hent
  rw [ConLeche.ProjTable.entry_levelParams] at hlpsT hlaw
  have hlen : (vals.map levelOfNat).length = tbl.levelParams.length := by simpa using hvals
  have hφ : Level.substFn φ tbl.levelParams (vals.map levelOfNat) =
      Level.substFn φ tbl.levelParams us :=
    substFn_congr_assign hlen hus (by rw [lv_levelOfNat]; exact hass)
  obtain ⟨hA, -⟩ := hlaw (vals.map levelOfNat) hlen
  rw [lv_levelOfNat] at hA
  obtain ⟨-, hTy, hfm⟩ := hA vs v hvs hsp hne hmem (Or.inr hv)
  rw [WellDenotedTy, WD_instLevels, eval_instLevels, hφ] at hTy
  rw [eval_instLevels, hφ] at hfm
  have hnf := ConLeche.projEntry_body_hasFvar m.wf hent []
  rw [ConLeche.Expr.hasFvar_instantiateLevelParams] at hnf
  refine ⟨_, ?_, FvarsOk.of_nil (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnf), hTy, hfm⟩
  rw [pushList_append]
  refine .cons ?_ fun tbl' ht' => ?_
  · rw [hfT]
    obtain ⟨hwT, hmT⟩ := const_subst (φ := φ) m hfT (us := vals.map levelOfNat)
      (by rw [hlen]; exact congrArg List.length hlpsT.symm) σ₀ ρ₀
    have hl : (ConstantInfo.indInfo cvT capsT).toConstantVal.levelParams = tbl.levelParams := hlpsT
    rw [hl, hφ, lv_levelOfNat] at hmT
    rw [hl, hφ] at hwT
    have hnT := (m.wf.consts _ (ConLeche.Env.find?_mem hfT)).1
    have := piBinders_sound m vs (Γ := []) .nil
      (FvarsOk.of_nil (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnT)) hwT hmT hsp hne
    rw [hvs] at this
    exact this
  · obtain rfl : tbl = tbl' := Option.some.inj (ht.symm.trans ht')
    refine ⟨by simp, Or.inr ⟨vals, vs, hvals, fun p hp => ?_, hvs, hsp, hne, hmem⟩⟩
    have hself : ∀ (ψ : Name → Nat) (ps : List Name), p ∈ ps →
        Level.assign ps (lv ψ (ps.map Level.param)) p = ψ p := by
      intro ψ ps
      induction ps with
      | nil => intro h; exact nomatch h
      | cons q ps ih =>
        intro h
        simp only [lv, List.map_cons, Level.assign]
        by_cases hq : q = p
        · subst hq; simp [Level.eval]
        · simp only [hq, ↓reduceIte]
          exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hq))
    rw [hself _ _ hp, ← assign_map_eval φ _ _ hus p hp]
    exact hass p hp

/-! ## The levels of a structure -/

/-- A residual read as the structure at its parameters: its members are in the structure. -/
theorem residualLevels_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} {ρ : BVarIdx → V}
    {S : Name} {tbl : ConLeche.ProjTable} {R : Expr} {us : List Level} {v : V}
    (h : ConLeche.residualLevels S tbl (some R) = some us)
    (hR : WellDenotedTy m.M φ σ ρ R) (hv : v ∈ˢ eval m.M φ σ ρ R) : InStruct m φ S tbl us v := by
  simp only [ConLeche.residualLevels] at h
  split at h
  case h_2 => exact nomatch h
  rename_i S' us' hfn
  split at h
  case isFalse => exact nomatch h
  rename_i hc
  obtain ⟨rfl, hn, hl⟩ := hc
  obtain rfl := Option.some.inj h
  have he : R = Expr.mkAppN (.const S' us') R.getAppArgs := by
    rw [← hfn]; exact (ConLeche.Expr.mkAppN_getApp R).symm
  have hev : eval m.M φ σ ρ R =
      appList (m.M S' (lv φ us')) (R.getAppArgs.map (eval m.M φ σ ρ)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ (.const S' us') R.getAppArgs
    rw [← he, eval_const] at h; exact h
  have hsp := hR.1
  rw [he, WD_mkAppN_iff, eval_const] at hsp
  refine ⟨hl, Or.inr ⟨lv φ us', R.getAppArgs.map (eval m.M φ σ ρ), by simpa using hl,
    fun _ _ => rfl, ?_, hsp.2.2, ?_, ?_⟩⟩
  · rw [List.length_map, ← ConLeche.Expr.numArgs_eq_length]; exact hn
  · rw [← hev]; exact hR.2.ne_pt
  · rw [← hev]; exact hv

/-- A member of a telescope whose residual is the structure, applied to a spine. -/
theorem residualLevels_peel {env : Env} (m : EnvModel V env) {σ : Nat → V} {ρ : BVarIdx → V}
    {S : Name} {tbl : ConLeche.ProjTable} {Ty : Expr} {us : List Level} {Hv : V} {xs : List V}
    (h : ConLeche.residualLevels S tbl (ConLeche.peelPisW env.find? xs.length Ty) = some us)
    (hT : WellDenotedTy m.M φ σ ρ Ty) (hmem : Hv ∈ˢ eval m.M φ σ ρ Ty)
    (hsp : SpineOk Hv xs) (hne : appList Hv xs ≠ pt) :
    InStruct m φ S tbl us (appList Hv xs) := by
  cases hp : ConLeche.peelPisW env.find? xs.length Ty with
  | none => rw [hp] at h; exact nomatch h
  | some R =>
    rw [hp] at h
    obtain ⟨hR, hv⟩ := peel_sound m xs hT hmem hsp hne hp
    exact residualLevels_sound m h hR hv

/-- A structure read at a stored type's own level parameters, at the use's levels. -/
theorem InStruct.subst {env : Env} {m : EnvModel V env} {S : Name} {tbl : ConLeche.ProjTable}
    {ks : List Name} {us vs : List Level} {v : V}
    (h : InStruct m (Level.substFn φ ks us) S tbl vs v) :
    InStruct m φ S tbl (vs.map (Level.subst ks us)) v := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simpa using hl, h.imp_right ?_⟩
  rintro ⟨vals, xs, h1, h2, h3⟩
  exact ⟨vals, xs, h1, by rw [lv_map_subst]; exact h2, h3⟩

/-- **The levels read are the subject's**: the subject, applied to `xs`, is the point or in
the structure at them. -/
theorem structLevels_sound {env : Env} (m : EnvModel V env) {σ : Nat → V}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} (hΓ : BindersOk m φ σ Γ ρ) :
    ∀ (e : Expr) {S : Name} {tbl : ConLeche.ProjTable} {us : List Level} (xs : List V),
      FvarsOk m.M φ σ e → WellDenoted m.M φ σ ρ e → SpineOk (eval m.M φ σ ρ e) xs →
      env.findTable? S = some tbl →
      ConLeche.structLevels env.find? env.findTable? Γ e S tbl xs.length = some us →
      appList (eval m.M φ σ ρ e) xs ≠ pt →
      InStruct m φ S tbl us (appList (eval m.M φ σ ρ e) xs) := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro S tbl us xs hσ hw hsp ht h hne
    rw [WD_app] at hw
    exact ihf (eval m.M φ σ ρ a :: xs) (hσ.of_subset LeavesSub.app_fn) hw.1 ⟨hw.2.2, hsp⟩ ht h hne
  | const c vs =>
    intro S tbl us xs hσ hw hsp ht h hne
    simp only [ConLeche.structLevels] at h
    split at h
    case h_2 => exact nomatch h
    rename_i ci hf
    split at h
    case isFalse => exact nomatch h
    rename_i hlen
    obtain ⟨us', h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hT, hm⟩ := const_subst (φ := φ) m hf hlen σ ρ
    exact (residualLevels_peel m h' hT hm hsp hne).subst
  | fvar k ty =>
    intro S tbl us xs hσ hw hsp ht h hne
    obtain ⟨hm, hT⟩ := hσ (k, ty) (by simp [Expr.fvarLeaves])
    exact residualLevels_peel m h hT hm hsp hne
  | bvar i =>
    intro S tbl us xs hσ hw hsp ht h hne
    simp only [ConLeche.structLevels] at h
    split at h
    · rename_i T hi
      obtain ⟨ρ', -, -, hT, hm⟩ := hΓ.get hi
      exact residualLevels_peel m h hT hm hsp hne
    · rename_i S' us' hi
      split at h
      case isFalse => exact nomatch h
      rename_i hc
      obtain ⟨rfl, hn⟩ := hc
      obtain rfl := Option.some.inj h
      obtain rfl := List.length_eq_zero_iff.mp hn
      obtain ⟨ρ', -, hb⟩ := hΓ.get hi
      exact hb tbl ht
    · exact nomatch h
  | proj S' i e ih =>
    intro S tbl us xs hσ hw hsp ht h hne
    simp only [ConLeche.structLevels] at h
    split at h
    case h_2 => exact nomatch h
    rename_i tbl' ht'
    split at h
    case isFalse => exact nomatch h
    rename_i hi
    split at h
    case h_2 => exact nomatch h
    rename_i vs hvs
    obtain ⟨us', hus', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [WD_proj] at hw
    rw [eval_proj] at hsp hne ⊢
    have hx : eval m.M φ σ ρ e ≠ pt := fun h0 => hne (by rw [h0, field_pt, appList_pt])
    have hin := ih [] (hσ.of_subset fun l hl => by simpa [Expr.fvarLeaves] using hl) hw.1
      trivial ht' hus' hx
    obtain ⟨ρ', -, -, hT, hm⟩ := field_sound m ht' hi hin hx
    exact (residualLevels_peel m hvs hT hm hsp hne).subst
  | _ => intro S tbl us xs _ _ _ _ h; simp [ConLeche.structLevels] at h

/-- **A projection's datum**, where it holds, is its field type's at the subject's levels. -/
theorem projPW_sound {env : Env} (m : EnvModel V env) {σ : Nat → V}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} (hΓ : BindersOk m φ σ Γ ρ)
    {S : Name} {tbl : ConLeche.ProjTable} {e : Expr} {o : Option ConLeche.PropWhen}
    {pw : ConLeche.PropWhen} (hσ : FvarsOk m.M φ σ e) (hw : WellDenoted m.M φ σ ρ e)
    (ht : env.findTable? S = some tbl)
    (h : ConLeche.projPW env.find? env.findTable? Γ S tbl e o = some pw)
    (hh : pw.holds φ = true) (hne : eval m.M φ σ ρ e ≠ pt) :
    ∃ pw' us, o = some pw' ∧ InStruct m φ S tbl us (eval m.M φ σ ρ e) ∧
      pw'.holds (Level.substFn φ tbl.levelParams us) = true := by
  cases o with
  | none => exact nomatch h
  | some pw' =>
    simp only [ConLeche.projPW] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp at hh
    · obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Level.holds_substPW] at hh
      exact ⟨pw', us, rfl, structLevels_sound m hΓ e [] hσ hw trivial ht hus hne, hh⟩

/-! ## The type reader -/

/-- **A type headed by a projection out of a structure is a truth value where its field's
stored type ends in a sort that is zero**, at the levels of the structure; as `proj_eq_pt`,
whatever established `InStruct`. -/
theorem proj_mem_univZero {env : Env} (m : EnvModel V env) {S : Name} {tbl : ConLeche.ProjTable}
    {us : List Level} {v : V} {i : Nat} {xs : List V} {pw : ConLeche.PropWhen}
    (ht : env.findTable? S = some tbl) (hi : i < tbl.numFields) (h : InStruct m φ S tbl us v)
    (hsp : SpineOk (ConLeche.field (i + 1) v) xs)
    (hne : appList (ConLeche.field (i + 1) v) xs ≠ pt)
    (hpw : ConLeche.residualPW (ConLeche.peelPisW env.find? xs.length (tbl.entry i).body) = some pw)
    (hh : pw.holds (Level.substFn φ tbl.levelParams us) = true) :
    appList (ConLeche.field (i + 1) v) xs ∈ˢ (univ 0 : V) := by
  have hv : v ≠ pt := fun h0 => hne (by rw [h0, field_pt, appList_pt])
  obtain ⟨ρ', -, -, hT, hm⟩ := field_sound m ht hi h hv
  exact residual_sound m hT hm hsp hne hpw hh

/-- The type reader at a head. -/
theorem headType_sound {env : Env} (m : EnvModel V env) {σ : Nat → V}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} (hΓ : BindersOk m φ σ Γ ρ)
    (e : Expr) (xs : List V) {pw : ConLeche.PropWhen}
    (hσ : FvarsOk m.M φ σ e) (hw : WellDenoted m.M φ σ ρ e) (hsp : SpineOk (eval m.M φ σ ρ e) xs)
    (hne : appList (eval m.M φ σ ρ e) xs ≠ pt)
    (h : ConLeche.headTypePW env.find? env.findTable? Γ e xs.length = some pw)
    (hh : pw.holds φ = true) : appList (eval m.M φ σ ρ e) xs ∈ˢ (univ 0 : V) := by
  cases e with
  | const c vs =>
    simp only [ConLeche.headTypePW] at h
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
    obtain ⟨hm, hT⟩ := hσ (k, ty) (by simp [Expr.fvarLeaves])
    exact residual_sound m hT hm hsp hne h hh
  | bvar i =>
    simp only [ConLeche.headTypePW] at h
    split at h
    case h_2 => exact nomatch h
    rename_i T hi
    obtain ⟨ρ', -, -, hT, hm⟩ := hΓ.get hi
    exact residual_sound m hT hm hsp hne h hh
  | proj S i e =>
    simp only [ConLeche.headTypePW] at h
    split at h
    case h_2 => exact nomatch h
    rename_i tbl ht
    split at h
    case isFalse => exact nomatch h
    rename_i hi
    rw [WD_proj] at hw
    rw [eval_proj] at hsp hne ⊢
    have hx : eval m.M φ σ ρ e ≠ pt := fun h0 => hne (by rw [h0, field_pt, appList_pt])
    obtain ⟨pw', us, hpw', hin, hh'⟩ := projPW_sound m hΓ
      (hσ.of_subset fun l hl => by simpa [Expr.fvarLeaves] using hl) hw.1 ht h hh hx
    exact proj_mem_univZero m ht hi hin hsp hne hpw' hh'
  | _ => simp [ConLeche.headTypePW] at h

/-- **A type whose sort reads zero at the levels is a truth value**, under binders whose
values are in their types and applied to a spine. -/
theorem typeSort_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} :
    ∀ (T : Expr) {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} (xs : List V)
      {pw : ConLeche.PropWhen}, BindersOk m φ σ Γ ρ →
      FvarsOk m.M φ σ T → WellDenoted m.M φ σ ρ T → SpineOk (eval m.M φ σ ρ T) xs →
      appList (eval m.M φ σ ρ T) xs ≠ pt →
      ConLeche.typeSortPWGo env.find? env.findTable? T Γ xs.length = some pw →
      pw.holds φ = true → appList (eval m.M φ σ ρ T) xs ∈ˢ (univ 0 : V) := by
  intro T
  induction T with
  | forallE A B _ ihB =>
    intro Γ ρ xs pw hΓ hσ hw hsp hne h hh
    cases xs with
    | cons x xs => simp [ConLeche.typeSortPWGo, ConLeche.headTypePW] at h
    | nil =>
      obtain ⟨hA, hB⟩ := WD_forallE_hoist hw
      rw [appList_nil, eval_forallE, univ_zero]
      refine piV_mem_univZero_of fun x hx => ?_
      rw [← univ_zero]
      exact ihB [] (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hA hx)
        (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) (hB x hx).1 trivial
        (hB x hx).2.ne_pt h hh
  | lam A B _ ihB =>
    intro Γ ρ xs pw hΓ hσ hw hsp hne h hh
    cases xs with
    | nil => simp [ConLeche.typeSortPWGo, ConLeche.headTypePW] at h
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
      exact ihB xs (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        ⟨hw.1, hw.2.1⟩ hx) (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        (hw.2.2 x hx) hsp' hne h hh
  | letE A v B _ _ ihB =>
    intro Γ ρ xs pw hΓ hσ hw hsp hne h hh
    rw [WD_letE] at hw
    exact ihB xs (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
      ⟨hw.1.1, hw.1.2.1⟩ hw.1.2.2) (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
      hw.2.2 hsp hne h hh
  | app f a ihf _ =>
    intro Γ ρ xs pw hΓ hσ hw hsp hne h hh
    rw [WD_app] at hw
    exact ihf (eval m.M φ σ ρ a :: xs) hΓ (hσ.of_subset LeavesSub.app_fn) hw.1 ⟨hw.2.2, hsp⟩
      hne h hh
  | sort u =>
    intro Γ ρ xs pw _ _ _ _ _ h hh
    obtain rfl := Option.some.inj h
    simp at hh
  | _ =>
    intro Γ ρ xs pw hΓ hσ hw hsp hne h hh
    exact headType_sound m hΓ _ xs hσ hw hsp hne h hh

/-- A graded type whose sort reads zero at the levels is a truth value. -/
theorem typeSort_mem {env : Env} (m : EnvModel V env) {σ : Nat → V} {T : Expr}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {pw : ConLeche.PropWhen}
    (hΓ : BindersOk m φ σ Γ ρ) (hσ : FvarsOk m.M φ σ T) (hT : WellDenotedTy m.M φ σ ρ T)
    (h : ConLeche.typeSortPWGo env.find? env.findTable? T Γ 0 = some pw)
    (hh : pw.holds φ = true) : eval m.M φ σ ρ T ∈ˢ (univ 0 : V) :=
  typeSort_sound m T [] hΓ hσ hT.1 trivial hT.2.ne_pt h hh

/-! ## The proof reader -/

/-- **A projection out of a structure is the point where its field's stored type reads as a
proposition**, at the levels of the structure.  What the reader sees of the subject serves to
establish `InStruct` only; any other way to it, the subject's inferred type included, does. -/
theorem proj_eq_pt {env : Env} (m : EnvModel V env) {S : Name} {tbl : ConLeche.ProjTable}
    {us : List Level} {v : V} {i : Nat} {pw : ConLeche.PropWhen}
    (ht : env.findTable? S = some tbl) (hi : i < tbl.numFields) (h : InStruct m φ S tbl us v)
    (hpw : ConLeche.fieldSortPW env.find? env.findTable? S tbl i = some pw)
    (hh : pw.holds (Level.substFn φ tbl.levelParams us) = true) :
    ConLeche.field (i + 1) v = pt := by
  by_cases hv : v = pt
  · rw [hv, field_pt]
  · obtain ⟨ρ, hΓ, hσ, hT, hm⟩ := field_sound m ht hi h hv
    exact mem_univ_zero (typeSort_mem m hΓ hσ hT hpw hh) hm

/-- The proof reader at a head. -/
theorem headProof_sound {env : Env} (m : EnvModel V env) {σ : Nat → V}
    {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} (hΓ : BindersOk m φ σ Γ ρ)
    (e : Expr) {pw : ConLeche.PropWhen}
    (hσ : FvarsOk m.M φ σ e) (hw : WellDenoted m.M φ σ ρ e)
    (h : ConLeche.headProofPW env.find? env.findTable? Γ e = some pw)
    (hh : pw.holds φ = true) : eval m.M φ σ ρ e = pt := by
  cases e with
  | const c vs =>
    simp only [ConLeche.headProofPW] at h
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
    exact mem_univ_zero (typeSort_mem m .nil
      (FvarsOk.of_nil (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnT)) hT h' hh) hm
  | fvar k ty =>
    obtain ⟨hm, hT⟩ := hσ (k, ty) (by simp [Expr.fvarLeaves])
    exact mem_univ_zero (typeSort_mem m .nil
      (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hT h hh) hm
  | bvar i =>
    simp only [ConLeche.headProofPW] at h
    split at h
    case h_2 => exact nomatch h
    rename_i T hi
    obtain ⟨ρ', hΓ', hσT, hT, hm⟩ := hΓ.get hi
    exact mem_univ_zero (typeSort_mem m hΓ' hσT hT h hh) hm
  | proj S i e =>
    simp only [ConLeche.headProofPW] at h
    split at h
    case h_2 => exact nomatch h
    rename_i tbl ht
    split at h
    case isFalse => exact nomatch h
    rename_i hi
    rw [WD_proj] at hw
    rw [eval_proj]
    by_cases hx : eval m.M φ σ ρ e = pt
    · rw [hx, field_pt]
    obtain ⟨pw', us, hpw', hin, hh'⟩ := projPW_sound m hΓ
      (hσ.of_subset fun l hl => by simpa [Expr.fvarLeaves] using hl) hw.1 ht h hh hx
    exact proj_eq_pt m ht hi hin hpw' hh'
  | sort _ | forallE _ _ | lit _ =>
    obtain rfl := Option.some.inj h
    simp at hh
  | _ => simp [ConLeche.headProofPW] at h

/-- **A term whose type's sort reads zero at the levels is the point**, through its λs,
`let`s and applications to its head. -/
theorem proof_sound {env : Env} (m : EnvModel V env) {σ : Nat → V} :
    ∀ (e : Expr) {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {pw : ConLeche.PropWhen},
      BindersOk m φ σ Γ ρ → FvarsOk m.M φ σ e → WellDenoted m.M φ σ ρ e →
      ConLeche.proofPWGo env.find? env.findTable? e Γ = some pw →
      pw.holds φ = true → eval m.M φ σ ρ e = pt := by
  intro e
  induction e with
  | lam A b _ ihb =>
    intro Γ ρ pw hΓ hσ hw h hh
    rw [WD_lam] at hw
    rw [eval_lam]
    exact lamV_eq_pt fun x hx =>
      ihb (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        ⟨hw.1, hw.2.1⟩ hx)
        (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) (hw.2.2 x hx) h hh
  | letE A v b _ _ ihb =>
    intro Γ ρ pw hΓ hσ hw h hh
    rw [WD_letE] at hw
    exact ihb (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
      ⟨hw.1.1, hw.1.2.1⟩ hw.1.2.2) (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
      hw.2.2 h hh
  | app f a ihf _ =>
    intro Γ ρ pw hΓ hσ hw h hh
    rw [WD_app] at hw
    rw [eval_app, ihf hΓ (hσ.of_subset LeavesSub.app_fn) hw.1 h hh, app_pt]
  | _ =>
    intro Γ ρ pw hΓ hσ hw h hh
    exact headProof_sound m hΓ _ hσ hw h hh

/-! ## The two answers -/

/-- The kernel's "definitely `Prop`" test on a datum holds at every valuation. -/
theorem holds_of_isProp {pw : ConLeche.PropWhen} (h : pw.isProp = true) (φ : Name → Nat) :
    pw.holds φ = true := by
  match pw, h with
  | .ifAllZero [], _ => rfl

/-- **A term whose stored data say "proof" is the point** — the `isProofFast` yes-arm's
justification. -/
theorem prf_of_isProofFast {env : Env} (m : EnvModel V env) {a : Expr}
    (h : ConLeche.isProofFast env.find? env.findTable? a = true)
    (σ : Nat → V) (hσ : FvarsOk m.M φ σ a) (hwa : WellDenoted m.M φ σ ρ₀ a) :
    eval m.M φ σ ρ₀ a = (pt : V) := by
  obtain ⟨pw, hpw, hprop⟩ := ConLeche.isProofFast_inv env.find? env.findTable? h
  exact proof_sound m a .nil hσ hwa hpw (holds_of_isProp hprop φ)

/-- The left side is the point: vacuous at the conditional motive. -/
theorem DefEq.proofFast_sound {env : Env} (m : EnvModel V env) {d : Nat} {a b : Expr}
    (ha : ConLeche.isProofFast env.find? env.findTable? a = true) :
    DefEqSem m.M φ d a b := fun _ _ σ hσa _ hwa _ hna _ =>
  absurd (prf_of_isProofFast m ha σ hσa hwa) hna

/-- The io claim at a type whose sort reads zero is the point, its hereditary half included:
a ∀'s body's sort reads alike. -/
theorem typeSort_pt {env : Env} (m : EnvModel V env) {σ : Nat → V} {pw : ConLeche.PropWhen}
    (hh : pw.holds φ = true) :
    ∀ (T : Expr) {Γ : List ConLeche.BinderTy} {ρ : BVarIdx → V} {v : V},
      BindersOk m φ σ Γ ρ → FvarsOk m.M φ σ T →
      ConLeche.typeSortPWGo env.find? env.findTable? T Γ 0 = some pw →
      IORel m.M φ σ ρ T v → v = pt := by
  intro T
  induction T with
  | forallE A B _ ihB =>
    intro Γ ρ v hΓ hσ h hv
    rcases hv with hv | hv | hv
    · exact hv
    · exact mem_univ_zero (typeSort_mem m hΓ hσ hv.1 h hh) hv.2
    · rw [IOHered_forallE] at hv
      obtain ⟨hA, -, ⟨x, hx, hne⟩, hall⟩ := hv
      exact absurd (ihB (hΓ.type (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) hA hx)
        (hσ.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]) h (hall x hx)) hne
  | _ =>
    intro Γ ρ v hΓ hσ h hv
    rcases hv.of_not_forallE (fun _ _ h => nomatch h) with hv | hv
    · exact hv
    · exact mem_univ_zero (typeSort_mem m hΓ hσ hv.1 h hh) hv.2

/-- **A type whose stored data say "proposition" has the io claim of one** — the
`isPropFast` yes-arm's justification. -/
theorem propPt_of_isPropFast {env : Env} (m : EnvModel V env) {d : Nat} {T : Expr}
    (h : ConLeche.isPropFast env.find? env.findTable? T = true) : PropPt m.M φ d T := by
  intro _ σ v hσ hv
  unfold ConLeche.isPropFast at h
  cases hp : ConLeche.typeSortPW env.find? env.findTable? T with
  | none => rw [hp] at h; exact nomatch h
  | some pw =>
    rw [hp] at h
    exact typeSort_pt m (holds_of_isProp h φ) T .nil hσ hp hv

/-! ## The answers inference completes -/

/-- **A term is the point where its head is**, at every value of the binders it is under. -/
theorem proofHead_pt {M : Name → List Nat → V} {σ : Nat → V} :
    ∀ (a : Expr) (ρ : BVarIdx → V), WellDenoted M φ σ ρ a →
      (∀ ρ', WellDenoted M φ σ ρ' (ConLeche.proofHead a) →
        eval M φ σ ρ' (ConLeche.proofHead a) = pt) → eval M φ σ ρ a = pt := by
  intro a
  induction a with
  | lam A b _ ihb =>
    intro ρ hw h
    rw [WD_lam] at hw
    rw [eval_lam]
    exact lamV_eq_pt fun x hx => ihb _ (hw.2.2 x hx) h
  | letE A v b _ _ ihb =>
    intro ρ hw h
    rw [WD_letE] at hw
    exact ihb _ hw.2.2 h
  | app f a ihf _ =>
    intro ρ hw h
    rw [WD_app] at hw
    rw [eval_app, ihf ρ hw.1 h, app_pt]
  | _ => intro ρ hw h; exact h ρ hw

/-- The head's leaves and scope are the term's. -/
theorem proofHead_sub {d : Nat} : ∀ {a : Expr}, a.WScoped d →
    (ConLeche.proofHead a).WScoped d ∧ LeavesSub (ConLeche.proofHead a) a
  | .lam _ b, h => by
    simp only [Expr.WScoped] at h
    obtain ⟨h1, h2⟩ := proofHead_sub h.2
    exact ⟨h1, fun l hl => by simp [Expr.fvarLeaves, h2 l hl]⟩
  | .letE _ _ b, h => by
    simp only [Expr.WScoped] at h
    obtain ⟨h1, h2⟩ := proofHead_sub h.2.2
    exact ⟨h1, fun l hl => by simp [Expr.fvarLeaves, h2 l hl]⟩
  | .app f _, h => by
    simp only [Expr.WScoped] at h
    obtain ⟨h1, h2⟩ := proofHead_sub h.1
    exact ⟨h1, fun l hl => by simp [Expr.fvarLeaves, h2 l hl]⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .forallE _ _, h | .lit _, h
  | .proj _ _ _, h => ⟨h, fun _ hl => hl⟩

/-- **The sort of a constant's stored type, inferred once at the constant's own level
parameters**, serves every use: the inference is read at the valuation of the use's levels. -/
theorem ProofTm.const_sound {env : Env} (m : EnvModel V env) {d : Nat} {a t : Expr}
    {cv : ConstantVal} {us : List Level} {l : Level}
    (hq : ConLeche.headQuery env.find? env.findTable? (ConLeche.proofHead a) = some (.sortOf cv us))
    (ht : InferSemIO m.M (Level.substFn φ cv.levelParams us) 0 cv.type t)
    (hr : RedSem m.M (Level.substFn φ cv.levelParams us) 0 t (.sort l))
    (hrr : ConLeche.Rules.Red env 0 t (.sort l))
    (hp : (Level.substPW cv.levelParams us (Level.zeronessOf l)).isProp = true) :
    ProofPt m.M φ d a := by
  intro _ σ _ hw
  refine proofHead_pt a ρ₀ hw fun ρ _ => ?_
  revert hq
  cases ConLeche.proofHead a with
  | const c vs =>
    intro hq
    simp only [ConLeche.headQuery] at hq
    split at hq
    case h_2 => exact nomatch hq
    rename_i ci hf
    split at hq
    case isFalse => exact nomatch hq
    rename_i hlen
    obtain ⟨rfl, rfl⟩ := ConLeche.HeadQuery.sortOf.inj (Option.some.inj hq)
    obtain ⟨hT, hm⟩ := const_subst (φ := φ) m hf hlen σ ρ
    obtain ⟨hnf, -, -, hbd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    obtain ⟨hfr, -, hσ⟩ := frame_closed (d := 0) (M := m.M)
      (φ := Level.substFn φ ci.toConstantVal.levelParams vs) (σ := σ) hnf hbd
    rw [WellDenotedTy, WD_closed hbd ρ ρ₀, eval_closed hbd ρ ρ₀] at hT
    rw [eval_closed hbd ρ ρ₀] at hm
    have hs := (sortSem_ofG (g := .io) ht hr (fun _ => hrr) hfr σ hσ fun _ => hT).2
    have h0 := holds_of_isProp hp φ
    rw [Level.holds_substPW, ConLeche.PropWhen.zeronessOf_sound] at h0
    rw [beq_iff_eq.mp h0] at hs
    exact mem_univ_zero hs hm
  | proj S i e =>
    intro hq
    simp only [ConLeche.headQuery] at hq
    repeat' split at hq
    all_goals simp [Option.map_eq_some_iff] at hq
  | _ => intro hq; exact nomatch hq

/-- **A projection at the levels of its subject's inferred type**: the subject is the point, or
in the structure its type reduces to (`InStruct`). -/
theorem ProofTm.proj_sound {env : Env} (m : EnvModel V env) {d : Nat} {a e te w : Expr}
    {S : Name} {tbl : ConLeche.ProjTable} {pw : ConLeche.PropWhen} {us : List Level}
    (hq : ConLeche.headQuery env.find? env.findTable? (ConLeche.proofHead a) =
      some (.levelsOf e S tbl pw))
    (ht : InferSemIO m.M φ d e te) (hr : RedSem m.M φ d te w)
    (hrr : ConLeche.Rules.Red env d te w)
    (hl : ConLeche.residualLevels S tbl (some w) = some us)
    (hp : (Level.substPW tbl.levelParams us pw).isProp = true) : ProofPt m.M φ d a := by
  intro hfa σ hσ hw
  obtain ⟨hws, hsub⟩ := proofHead_sub hfa.1
  refine proofHead_pt a ρ₀ hw fun ρ hwh => ?_
  revert hq hws hsub hwh
  cases ConLeche.proofHead a with
  | const c vs =>
    intro hq
    simp only [ConLeche.headQuery] at hq
    repeat' split at hq
    all_goals exact nomatch hq
  | proj S' i e' =>
    intro hq hws hsub hwh
    simp only [ConLeche.headQuery] at hq
    split at hq
    case isFalse => exact nomatch hq
    rename_i hbd
    split at hq
    case h_2 => exact nomatch hq
    rename_i tbl' htbl
    split at hq
    case isFalse => exact nomatch hq
    rename_i hi
    obtain ⟨pw', hpw, heq⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConLeche.HeadQuery.levelsOf.inj heq
    have hsube : LeavesSub e' a := fun l h => hsub l (by simpa [Expr.fvarLeaves] using h)
    have hfe : Frame d e' :=
      ⟨by simpa only [Expr.WScoped] using hws, hbd, fun l h => hfa.2.2 l (hsube l h)⟩
    rw [WD_proj, WD_closed hbd ρ ρ₀] at hwh
    rw [eval_proj, eval_closed hbd ρ ρ₀]
    have hh := holds_of_isProp hp φ
    rw [Level.holds_substPW] at hh
    obtain ⟨hft, hst, hrow⟩ := ht hfe
    have hσe := hσ.of_subset hsube
    refine proj_eq_pt m htbl hi ?_ hpw hh
    have hlen : us.length = tbl'.levelParams.length := by
      simp only [ConLeche.residualLevels] at hl
      split at hl
      case h_2 => exact nomatch hl
      split at hl
      case isFalse => exact nomatch hl
      rename_i hc
      exact Option.some.inj hl ▸ hc.2.2
    rcases (hrow σ hσe hwh.1).1 with h | h | h
    · exact ⟨hlen, Or.inl h⟩
    · obtain ⟨hT, hm⟩ := h
      obtain ⟨hT', heq⟩ := (hr hft).2.2 σ (hσe.of_subset hst) hT.1 hT.2.ne_pt
      exact residualLevels_sound m hl ⟨hT', heq ▸ hT.2⟩ (heq ▸ hm)
    · obtain ⟨_, _, rfl⟩ := h.forallE
      rw [ConLeche.Rules.Red.rigid hrr trivial] at hl
      exact nomatch hl
  | _ => intro hq; exact nomatch hq

end ConLeche.Model.Rules

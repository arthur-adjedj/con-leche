module

public import ConLeche.Verify.Rules.Defs
import ConLeche.Rules.Derived
import ConLeche.Verify.InferLemmas

public section

/-!
# The certificate bridges (task #305, lane B1)

The helpers of `Core.lean` that several bodies call — the telescope
certificate, the list walk, the two proof-irrelevance tests, the three
structure certificates, η, the stuck cascade, the same-head
short-circuit, the `Bool.true` shortcut — each bridged over any record
`r` whose slots are bridged (inside the knot induction's step, `r` is
the approximation record; at the knot, `pureFns .verified eager env`).

Each theorem's proof is the site's `Verify` inversion lemma
(`iotaCertsFull_step_inv`, `defEqList_step_inv`, `proofIrrel_inv`,
`propIrrel_inv`, `structEtaCertWith_inv`, `structEtaCert_inv`,
`structUnitCert_inv`, `etaCert_inv`,
`defeqSpine_inv`; `stuckIrrel` has none yet
and is inverted by hand) followed by the one rule.
-/

namespace ConLeche.Rules

variable {lim : Nat}

variable {μ : CoreConfig} {eager : Bool} {env : Env} {r : CoreFns}

/-- `iotaCertsFull` ⇒ `CertsF` (`iotaCertsFull_step_inv`; every slot
through `hi` and `hd`; task #342 L10). -/
theorem iotaCertsFull_bridge (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer) :
    ∀ {d : Nat} {ty : Expr} {args : List Expr},
      iotaCertsFull r env d ty args = .ok true →
      CertsF env d ty args := by
  intro d ty args
  induction args generalizing ty with
  | nil => intro _; exact .nil
  | cons arg rest ih =>
    match ty with
    | .forallE ty₀ body =>
      intro h
      obtain ⟨ta, hta, hde, hrest⟩ := iotaCertsFull_step_inv h
      exact .cert (hi hta) (hd hde) (ih hrest)
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _
    | .letE _ _ _ | .lit _ | .proj _ _ _ =>
      intro h
      simp [iotaCertsFull, pure, Except.pure] at h

/-- `defEqList` ⇒ `DefEqList` (`defEqList_step_inv`). -/
theorem defEqList_bridge (hd : DefEqBridge env r.defeq) :
    ∀ {d : Nat} {as bs : List Expr},
      defEqList r env d as bs = .ok true →
      DefEqList env d as bs := by
  intro d as
  induction as with
  | nil =>
    intro bs h
    match bs with
    | [] => exact .nil
    | _ :: _ =>
      simp [defEqList, pure, Except.pure] at h
  | cons a as ih =>
    intro bs h
    match bs with
    | [] =>
      simp [defEqList, pure, Except.pure] at h
    | b :: bs =>
      obtain ⟨hab, hrest⟩ := defEqList_step_inv h
      exact .cons (hd hab) (ih hrest)

/-- `isPropType` ⇒ `PropTy` (`isPropType_inv`). -/
theorem isPropType_bridge (hw : WhnfBridge env r.whnf)
    (hio : InferIOBridge env r.inferIO) {d : Nat} {T : Expr}
    (h : isPropType r env d T = .ok true) : PropTy env d T := by
  rcases isPropType_inv h with hf | ⟨tt, u, htt, hwt, hu⟩
  · exact .fast hf
  · exact .sort (hio htt) (hw hwt) hu

/-- `proofIrrel` ⇒ `ProofTm` (`proofIrrel_inv`, `headIsProof_inv`). -/
theorem proofTm_bridge (hw : WhnfBridge env r.whnf) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a : Expr} (h : proofIrrel r env d a = .ok true) : ProofTm env d a := by
  rcases proofIrrel_inv h with h | h | ⟨ta, hta, hp⟩
  · exact .fast h
  · rcases headIsProof_inv h with ⟨cv, us, t, l, hq, ht, hl, hp⟩ |
      ⟨e, S, tbl, pw, te, w, us, hq, ht, hwh, hus, hp⟩
    · exact .const hq (hio ht) (hw hl) hp
    · exact .proj hq (hio ht) (hw hwh) hus hp
  · exact .type (hio hta) (isPropType_bridge hw hio hp)

/-- `proofIrrel` on the left side ⇒ `DefEq.proofIrrel`. -/
theorem proofIrrel_bridge (hw : WhnfBridge env r.whnf) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr} (h : proofIrrel r env d a = .ok true) : DefEq env d a b :=
  .proofIrrel (proofTm_bridge hw hio h)

/-- `propIrrel` ⇒ `DefEq.proofFast` (at either side) or `DefEq.proofIrrel`
(`propIrrel_inv`). -/
theorem propIrrel_bridge (hw : WhnfBridge env r.whnf) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr}
    (h : propIrrel r env d a b = .ok true) :
    DefEq env d a b := by
  rcases propIrrel_inv h with (hfa | hfb) | h
  · exact .proofFast hfa
  · exact .symm (.proofFast hfb)
  · exact proofIrrel_bridge hw hio h

/-- `structEtaCertWith` at a given head-normal type ⇒ `DefEq.structEta`
(`structEtaCertWith_inv`).  The two runs that produced `wtb` are
`structEtaCert`'s, so they are hypotheses here. -/
theorem structEtaCertWith_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b tb wtb : Expr}
    (htb : r.inferIO d b = .ok tb)
    (hwtb : r.whnf d tb = .ok wtb)
    (h : structEtaCertWith r env d a b wtb = .ok true) :
    DefEq env d a b := by
  obtain ⟨c, us, cvc, cnP, cnF, cT, T, us', cvT, caps, tbl,
    hfn, hfc, hlen, hwfn, hfT, htbl, heta, hctor, hplen, hulen,
    hlps, hus, hpar, hfields⟩ :=
    structEtaCertWith_inv h
  exact .structEta (hio htb) (hw hwtb) hfn hfc hlen hwfn hfT
    htbl heta hctor hplen hulen hlps hus
    (defEqList_bridge hd hpar) (defEqList_bridge hd hfields)

/-- `structEtaFull` ⇒ `DefEq.structEta` (`structEtaFull_inv`, then
`structEtaCertWith_bridge`). -/
theorem structEtaFull_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr}
    (h : structEtaFull r env d a b = .ok true) :
    DefEq env d a b := by
  obtain ⟨tb, wtb, htb, hwtb, h'⟩ := structEtaFull_inv h
  exact structEtaCertWith_bridge hw hd hio htb hwtb h'

/-- `structEtaExpand` ⇒ `DefEqExpand`: one `step` per binder, `done`
by `structEtaFull_bridge`. -/
theorem structEtaExpand_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO) :
    ∀ (k d : Nat) {a b t : Expr},
      structEtaExpand r env k d a b t = .ok true →
      DefEqExpand env d a b t
  | 0, d, a, b, t, h => .done (structEtaFull_bridge hw hd hio (by
      rw [structEtaExpand] at h; exact h))
  | k + 1, d, a, b, t, h => by
    obtain ⟨dom, body, rfl, h'⟩ := structEtaExpand_succ_inv h
    exact .step (structEtaExpand_bridge hw hd hio k (d + 1) h')

/-- `structEtaCert` ⇒ `DefEq.structEta` (fully applied) or
`DefEq.etaExpand` (partially applied) (`structEtaCert_inv`). -/
theorem structEtaCert_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr}
    (h : structEtaCert r env d a b = .ok true) :
    DefEq env d a b := by
  rcases structEtaCert_inv h with h' | ⟨k, ta, tb, hna, hnb, hta, htb, hde, hex⟩
  · exact structEtaFull_bridge hw hd hio h'
  · exact .etaExpand hna hnb (hio hta) (hio htb)
      (hd hde) (structEtaExpand_bridge hw hd hio k d hex)

/-- `unitLikeFields` ⇒ `UnitFields`, given the field test's bridge. -/
theorem unitLikeFields_bridge (hw : WhnfBridge env r.whnf)
    (hio : InferIOBridge env r.inferIO) {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ {d : Nat} {e : Expr}, ul d e = .ok true → UnitLike env d e) :
    ∀ (n d : Nat) {t : Expr},
      unitLikeFields r env ul n d t = .ok true →
      UnitFields env d t n
  | 0, _, _, _ => .nil
  | n + 1, d, t, h => by
    obtain ⟨dom, body, rfl, hok, hrest⟩ := unitLikeFields_succ_inv h
    have ih := unitLikeFields_bridge hw hio hul n (d + 1) hrest
    rcases hok with hp | hu
    · exact .prop (isPropType_bridge hw hio hp) ih
    · exact .unit (hul hu) ih

/-- `unitLikeStruct` ⇒ the `struct` rule (`unitLikeStruct_inv`),
given the reduction to `w`. -/
theorem unitLikeStruct_bridge (hw : WhnfBridge env r.whnf)
    (hio : InferIOBridge env r.inferIO) {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ {d : Nat} {e : Expr}, ul d e = .ok true → UnitLike env d e)
    {d : Nat} {T w : Expr} (hr : Red env d T w)
    (h : unitLikeStruct r ul env d w = .ok true) :
    UnitLike env d T := by
  obtain ⟨tele, n, hsh, hf⟩ := unitLikeStruct_inv h
  exact .struct hr hsh (unitLikeFields_bridge hw hio hul n d hf)

/-- `unitLikeLoop` ⇒ `UnitLike` (`unitLikeLoop_succ_inv`, by induction on
the budget). -/
theorem unitLikeLoop_bridge (hw : WhnfBridge env r.whnf)
    (hio : InferIOBridge env r.inferIO) :
    ∀ (f : Nat) {d : Nat} {T : Expr},
      unitLikeLoop r env f d T = .ok true → UnitLike env d T
  | 0, d, T, h => by
    simp [unitLikeLoop, pure, Except.pure] at h
  | f + 1, d, T, h => by
    obtain ⟨w, hwh, hpi | hs⟩ := unitLikeLoop_succ_inv h
    · obtain ⟨dom, body, rfl, h'⟩ := hpi
      exact .pi (hw hwh) (unitLikeLoop_bridge hw hio f h')
    · exact unitLikeStruct_bridge hw hio (fun h => unitLikeLoop_bridge hw hio f h) (hw hwh) hs

/-- `structUnitCert` ⇒ `DefEq.unitLike` (`structUnitCert_inv`). -/
theorem structUnitCert_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {a b : Expr}
    (h : structUnitCert r env d a b = .ok true) :
    DefEq env d a b := by
  obtain ⟨ta, wta, tb, wtb, hta, hwta, hnA, hul, htb, hwtb, hnB, hde⟩ :=
    structUnitCert_inv h
  exact .unitLike (hio hta) (hw hwta) hnA
    (unitLikeLoop_bridge hw hio _ hul) (hio htb) (hw hwtb) hnB (hd hde)

/-- `etaCert` ⇒ `DefEq.eta` (`etaCert_inv`): the λ's opened body's
full-grade type against the ∀'s body is the checker's η check. -/
theorem etaCert_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {ty body b : Expr}
    (h : etaCert (.verified lim) r env d ty body b = .ok true) :
    DefEq env d (.lam ty body) b := by
  obtain ⟨hneu, tb, ty₂, fb, htb, hwtb, hdty, hdbody, hT2⟩ := etaCert_inv h
  obtain ⟨t₁, ht₁, hdt⟩ := hT2 rfl
  exact .eta hneu (hio htb) (hw hwtb) (hd hdty) (hd hdbody)
    (hi ht₁) (hd hdt)

/-- `defeqSpine` ⇒ `DefEq.constSpine` (`defeqSpine_inv`). -/
theorem defeqSpine_bridge (hd : DefEqBridge env r.defeq)
    {d : Nat} {a b : Expr}
    (h : defeqSpine r env d a b = .ok true) :
    DefEq env d a b := by
  obtain ⟨n, us, us', ha, hb, -, hus, hl⟩ := defeqSpine_inv h
  have hr := (defEqList_bridge hd hl).reverse
  rw [List.reverse_reverse, List.reverse_reverse] at hr
  exact .constSpine ha hb hus hr

end ConLeche.Rules

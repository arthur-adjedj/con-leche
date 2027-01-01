module

public import ConLeche.Kernel.ExprOps

@[expose] public section

/-!
# Fast prop-ness off the head symbol (task #168)

Two pure readers that answer "is this type a proposition?" / "is this
term a proof?" from the **head symbol, the arity and the residual sorts of stored
types** — no inference, no reduction, no memo.

Prop-ness is invariant under application: `zeronessOf (imax u v) =
zeronessOf v`, so the zero-ness of the sort of the type of `c a⃗` is
that of `c`'s *stored* type at every arity, over-application included.
The datum a head-symbol reader needs is therefore **one `PropWhen` per
constant** — the zero-ness of the sort of its type, read off the
residual sort of its stored type and instantiated at the use's levels
by `substPW`.

**Nothing is instantiated.**  The readers walk under binders with the
list of the enclosing binders' types (`BinderTy`), so a bound variable
at the head is read off its binder, as a free variable is off the type
it carries.  A type `(fun x => B) a` or `let x := v; B` is a
proposition where `B` is.

**Projections** are read off the field's stored type
(`ProjTable.bodies`), at the levels the subject's structure is at.
Where the field's type is never a proposition they do not matter; else
they are read off the subject's head too (`structLevels`).  A subject
whose structure is not visible there has no datum: `.proj S i e` says
nothing about `e`'s type, and neither does the model's invariant
(`WellDenoted`), so only a subject seen to be in `S` lets the field's
type speak.

Both readers are three-valued (`some pw` = the datum, `none` = unknown,
fall back to inference).  At most heads without an answer a single inference supplies it: of
the sort of a constant's stored type, or of a projection's subject (`headQuery`, which
`headIsProof` of `ConLeche/Kernel/Core.lean` runs).  The kernel's verdict on a datum is exactly the
slow path's `Level.isEquiv u .zero`: `pw == (.ifAllZero [])` ⟺ the
sort is zero at every valuation.

The **"definitely not a proof" arm** (`notProofFast`) needs no model theorem: refusing the
proof-irrelevance shortcut is always sound; its obligation is
kernel-level agreement with the slow path, which the censuses
record (DESIGN.md, task #168 and "Head-symbol readers under binders and
projections").  The **"definitely a proof" arm** is
justified by the squash regime (`prf_of_isProofFast`,
`ConLeche/Model/Rules/ProofFastSound.lean`), and the "definitely a
proposition" arm with it (`propPt_of_isPropFast`).
-/

namespace ConLeche

/-- The number of arguments of an application spine. -/
def Expr.numArgs : Expr → Nat
  | .app f _ => numArgs f + 1
  | _ => 0

/-- `k` *syntactic* ∀ binders peeled off, whatever their domains (no substitution). -/
def Expr.peelPis : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .forallE _ b => peelPis k b
  | _ + 1, _ => none

/-- The zero-ness datum of the sort of a *residual type*: a `Sort u`
residual says the type inhabits `Sort u`.  (A ∀ residual would mean
the applied head is a function, not a type — unreachable on
well-typed input, and unknown here.) -/
def residualPW : Option Expr → Option PropWhen
  | some (.sort u) => some (Level.zeronessOf u)
  | _ => none

/-- The body of a λ-telescope that is a single bound variable: `some
(k, j)` for `fun x₁ … x_k => x_{k-j}` (the shape of `outParam`,
`semiOutParam`, `optParam`, `autoParam`). -/
def lamProj? : Nat → Expr → Option (Nat × Nat)
  | k, .lam _ b => lamProj? (k + 1) b
  | k, .bvar j => if j < k then some (k, j) else none
  | _, _ => none

/-- Unfold an identity-like wrapper (a definition whose
value is `fun x₁ … x_k => x_i`, e.g. `outParam`) at the head of a
residual type, `fuel` times at most; definitional (δ then β). -/
def unwrapIdDefs (find? : Name → Option ConstantInfo) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e =>
    match e.getAppFn with
    | .const c _ =>
      match find? c with
      | some (.defnInfo _ v _) =>
        match lamProj? 0 v with
        | some (k, j) =>
          let args := e.getAppArgs
          if k ≤ args.length && args.length == k then
            unwrapIdDefs find? fuel (args.getD (k - 1 - j) e)
          else e
        | none => e
      | _ => e
    | _ => e

/-- `Expr.peelPis` through identity-like wrappers (`outParam (α → Sort u)`). -/
def peelPisW (find? : Name → Option ConstantInfo) : Nat → Expr → Option Expr
  | 0, e => some (unwrapIdDefs find? 4 e)
  | k + 1, .forallE _ b => peelPisW find? k b
  | k + 1, e =>
    match unwrapIdDefs find? 4 e with
    | .forallE _ b => peelPisW find? k b
    | _ => none

/-- **What a reader knows of an enclosing binder**: the type it is declared at (a ∀'s, a λ's
or a `let`'s, scoped under the binders outside it), or, for the subject of a projection's
stored type, the structure it is in and the levels. -/
inductive BinderTy where
  | type (T : Expr)
  | struct (S : Name) (us : List Level)

/-- The types of a telescope's first `n` binders, innermost first; nothing where there are
fewer. -/
def piBinders : Nat → Expr → List BinderTy → List BinderTy
  | 0, _, acc => acc
  | n + 1, .forallE A b, acc => piBinders n b (.type A :: acc)
  | _ + 1, _, _ => []

/-- The binders a projection-table body is scoped under (`ProjTable.bodies`): the subject,
then the structure's parameters, typed by the former's telescope. -/
def fieldBinders (find? : Name → Option ConstantInfo) (S : Name) (tbl : ProjTable) :
    List BinderTy :=
  .struct S (tbl.levelParams.map .param) ::
    match find? S with
    | some ci => piBinders tbl.numParams ci.toConstantVal.type []
    | none => []

/-- The levels of a residual type that is the structure `S` at its parameters. -/
def residualLevels (S : Name) (tbl : ProjTable) : Option Expr → Option (List Level)
  | some R =>
    match R.getAppFn with
    | .const S' us =>
      if S' = S ∧ R.numArgs = tbl.numParams ∧ us.length = tbl.levelParams.length then some us
      else none
    | _ => none
  | none => none

/-- **The levels at which a term is in the structure `S`** (table `tbl`), the term being
applied to `n` further arguments, read off its head's declared type: a constant's stored type
(level-instantiated), a variable's declared type, a projection's field type at the levels of
its own subject. -/
def structLevels (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (Γ : List BinderTy) : Expr → Name → ProjTable → Nat → Option (List Level)
  | .app f _, S, tbl, n => structLevels find? findTable? Γ f S tbl (n + 1)
  | .const c us, S, tbl, n =>
    match find? c with
    | some ci =>
      let cv := ci.toConstantVal
      if us.length = cv.levelParams.length then
        (residualLevels S tbl (peelPisW find? n cv.type)).map
          (·.map (Level.subst cv.levelParams us))
      else none
    | none => none
  | .fvar _ ty, S, tbl, n => residualLevels S tbl (peelPisW find? n ty)
  | .bvar i, S, tbl, n =>
    match Γ[i]? with
    | some (.type T) => residualLevels S tbl (peelPisW find? n T)
    | some (.struct S' us) => if S' = S ∧ n = 0 then some us else none
    | none => none
  | .proj S' i e, S, tbl, n =>
    match findTable? S' with
    | some tbl' =>
      if i < tbl'.numFields then
        match residualLevels S tbl (peelPisW find? n (tbl'.entry i).body) with
        | some vs =>
          (structLevels find? findTable? Γ e S' tbl' 0).map fun us =>
            vs.map (Level.subst tbl'.levelParams us)
        | none => none
      else none
    | none => none
  | _, _, _, _ => none

/-- **A projection's datum**, from its field type's (`pw`, over the structure's level
parameters): a datum that is `never` holds at any levels, and whatever the subject; any other
is read at the levels of the subject's structure. -/
def projPW (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (Γ : List BinderTy) (S : Name) (tbl : ProjTable) (e : Expr) :
    Option PropWhen → Option PropWhen
  | some pw =>
    if pw.isNever then some .never
    else (structLevels find? findTable? Γ e S tbl 0).map fun us =>
      Level.substPW tbl.levelParams us pw
  | none => none

/-- The datum of a type-former application's *head* at `n` arguments: the declared type's
residual after `n` syntactic binders is read by `residualPW`. -/
def headTypePW (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (Γ : List BinderTy) : Expr → Nat → Option PropWhen
  | .const I us, n =>
    match find? I with
    | some ci =>
      let cv := ci.toConstantVal
      if us.length = cv.levelParams.length then
        (residualPW (peelPisW find? n cv.type)).map
          (Level.substPW cv.levelParams us)
      else none
    | none => none
  | .fvar _ ty, n => residualPW (peelPisW find? n ty)
  | .bvar i, n =>
    match Γ[i]? with
    | some (.type T) => residualPW (peelPisW find? n T)
    | _ => none
  | .proj S i e, n =>
    match findTable? S with
    | some tbl =>
      if i < tbl.numFields then
        projPW find? findTable? Γ S tbl e (residualPW (peelPisW find? n (tbl.entry i).body))
      else none
    | none => none
  | _, _ => none

/-- The walk of `typeSortPW`, under the binders `Γ` and at a type applied to `n` arguments: a
∀'s prop-ness is its codomain's (`zeronessOf (imax u v) = zeronessOf v`), an applied λ's and a
`let`'s their body's; then the residual's head is read. -/
def typeSortPWGo (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable) :
    Expr → List BinderTy → Nat → Option PropWhen
  | .forallE A b, Γ, 0 => typeSortPWGo find? findTable? b (.type A :: Γ) 0
  | .lam A b, Γ, n + 1 => typeSortPWGo find? findTable? b (.type A :: Γ) n
  | .letE A _ b, Γ, n => typeSortPWGo find? findTable? b (.type A :: Γ) n
  | .app f _, Γ, n => typeSortPWGo find? findTable? f Γ (n + 1)
  | .sort _, _, _ => some .never
  | h, Γ, n => headTypePW find? findTable? Γ h n

/-- `typeSortPWGo` at a type whose head is a constant or a free variable, which read no
enclosing binder: no answer elsewhere. -/
def typeSortPWHead (find? : Name → Option ConstantInfo) : Expr → Option PropWhen
  | .forallE _ b => typeSortPWHead find? b
  | .sort _ => some .never
  | R => headTypePW find? (fun _ => none) [] R.getAppFn R.numArgs

/-- `typeSortPWGo`, compiled (`typeSortPWGo_eq_typeSortPWGoFast`): the binders' list is built
only where the walk without it has no answer. -/
@[inline] def typeSortPWGoFast (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (T : Expr) (Γ : List BinderTy) (n : Nat) :
    Option PropWhen :=
  if n = 0 then
    match typeSortPWHead find? T with
    | none => typeSortPWGo find? findTable? T Γ n
    | pw => pw
  else typeSortPWGo find? findTable? T Γ n

theorem typeSortPWGo_getAppFn {find? : Name → Option ConstantInfo}
    {findTable? : Name → Option ProjTable} {Γ : List BinderTy} : ∀ (T : Expr) (n : Nat),
    typeSortPWGo find? findTable? T Γ n =
      typeSortPWGo find? findTable? T.getAppFn Γ (n + T.numArgs)
  | .app f a, n => by
    show typeSortPWGo find? findTable? f Γ (n + 1) =
      typeSortPWGo find? findTable? f.getAppFn Γ (n + (f.numArgs + 1))
    rw [typeSortPWGo_getAppFn f (n + 1)]
    congr 1; omega
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _
  | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem typeSortPWHead_some {find? : Name → Option ConstantInfo}
    {findTable? : Name → Option ProjTable} {pw : PropWhen} (T : Expr) (Γ : List BinderTy)
    (h : typeSortPWHead find? T = some pw) :
    typeSortPWGo find? findTable? T Γ 0 = some pw := by
  induction T generalizing Γ with
  | forallE A b _ ihb => exact ihb _ h
  | sort _ => exact h
  | _ =>
    rw [typeSortPWGo_getAppFn, Nat.zero_add]
    revert h
    unfold typeSortPWHead
    generalize Expr.getAppFn _ = hd
    cases hd <;> first | exact id | exact fun h => nomatch h

@[csimp] theorem typeSortPWGo_eq_typeSortPWGoFast : @typeSortPWGo = @typeSortPWGoFast := by
  funext find? findTable? T Γ n
  unfold typeSortPWGoFast
  split
  · subst n
    split
    · rfl
    · rename_i hne
      obtain ⟨pw, h⟩ := Option.ne_none_iff_exists'.mp hne
      rw [h, typeSortPWHead_some T Γ h]
  · rfl

/-- The zero-ness datum of the sort of the *type* `T` ("is `T` a
proposition?"), read off `T`'s shape: a ∀ telescope's is its
codomain's; a sort's sort is never zero; a type-former application
reads its head's stored or declared type, peels the arity syntactically
and reads the residual.  `none` = unknown. -/
@[inline] def typeSortPW (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (T : Expr) : Option PropWhen :=
  typeSortPWGo find? findTable? T [] 0

/-- The zero-ness datum of the sort of a field's stored type. -/
def fieldSortPW (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (S : Name) (tbl : ProjTable) (i : Nat) : Option PropWhen :=
  typeSortPWGo find? findTable? (tbl.entry i).body (fieldBinders find? S tbl) 0

/-- `fieldSortPW`, compiled: the field's binders are collected only where they are read. -/
def fieldSortPWFast (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable)
    (S : Name) (tbl : ProjTable) (i : Nat) : Option PropWhen :=
  match typeSortPWHead find? (tbl.entry i).body with
  | none => typeSortPWGo find? findTable? (tbl.entry i).body (fieldBinders find? S tbl) 0
  | pw => pw

@[csimp] theorem fieldSortPW_eq_fieldSortPWFast : @fieldSortPW = @fieldSortPWFast := by
  funext find? findTable? S tbl i
  unfold fieldSortPWFast
  split
  · rfl
  · rename_i hne
    obtain ⟨pw, h⟩ := Option.ne_none_iff_exists'.mp hne
    rw [h]
    exact typeSortPWHead_some _ _ h

/-- The datum of a term's *head* under the binders `Γ` (any arity): a constant head answers
from its stored type (prop-ness is invariant under application), a variable from its declared
type, a projection from its field's (`projPW`); sorts, ∀s and literals are never proofs. -/
def headProofPW (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (Γ : List BinderTy) : Expr → Option PropWhen
  | .const c us =>
    match find? c with
    | some ci =>
      let cv := ci.toConstantVal
      if us.length = cv.levelParams.length then
        (typeSortPW find? findTable? cv.type).map (Level.substPW cv.levelParams us)
      else none
    | none => none
  | .fvar _ ty => typeSortPW find? findTable? ty
  | .bvar i =>
    match Γ[i]? with
    | some (.type T) => typeSortPWGo find? findTable? T (Γ.drop (i + 1)) 0
    | _ => none
  | .sort _ | .forallE .. | .lit _ => some .never
  | .proj S i e =>
    match findTable? S with
    | some tbl =>
      if i < tbl.numFields then
        projPW find? findTable? Γ S tbl e (fieldSortPW find? findTable? S tbl i)
      else none
    | none => none
  | _ => none

/-- The walk of `proofPW`, under the binders `Γ`. -/
def proofPWGo (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) : Expr → List BinderTy → Option PropWhen
  | .lam A b, Γ => proofPWGo find? findTable? b (.type A :: Γ)
  | .letE A _ b, Γ => proofPWGo find? findTable? b (.type A :: Γ)
  | .app f _, Γ => proofPWGo find? findTable? f Γ
  | h, Γ => headProofPW find? findTable? Γ h

/-- `proofPWGo` without the binders' list, as `typeSortPWHead`. -/
def proofPWHead (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable) :
    Expr → Option PropWhen
  | .lam _ b => proofPWHead find? findTable? b
  | .letE _ _ b => proofPWHead find? findTable? b
  | .app f _ => proofPWHead find? findTable? f
  | .bvar _ | .proj .. => none
  | h => headProofPW find? findTable? [] h

/-- `proofPWGo`, compiled (`proofPWGo_eq_proofPWGoFast`). -/
@[inline] def proofPWGoFast (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (a : Expr) (Γ : List BinderTy) : Option PropWhen :=
  match proofPWHead find? findTable? a with
  | none => proofPWGo find? findTable? a Γ
  | pw => pw

theorem proofPWHead_some {find? : Name → Option ConstantInfo}
    {findTable? : Name → Option ProjTable} {pw : PropWhen} (a : Expr) (Γ : List BinderTy)
    (h : proofPWHead find? findTable? a = some pw) :
    proofPWGo find? findTable? a Γ = some pw := by
  induction a generalizing Γ with
  | lam A b _ ihb => exact ihb _ h
  | letE A v b _ _ ihb => exact ihb _ h
  | app f x ihf _ => exact ihf Γ h
  | _ => first | exact h | exact nomatch h

@[csimp] theorem proofPWGo_eq_proofPWGoFast : @proofPWGo = @proofPWGoFast := by
  funext find? findTable? a Γ
  unfold proofPWGoFast
  split
  · rfl
  · rename_i hne
    obtain ⟨pw, h⟩ := Option.ne_none_iff_exists'.mp hne
    rw [h, proofPWHead_some a Γ h]

/-- The zero-ness datum of the sort of the *type* of `a` ("is `a` a
proof?"), read off `a`'s head symbol at any arity: a constant or
variable head answers from its stored/declared type; a λ answers from its body
(a λ's type is a ∀ whose prop-ness is its codomain's, the body's type),
a `let` from its body, and an application from its function (prop-ness
is invariant under application, so a β-redex's is its λ's); sorts, ∀s
and literals are never proofs.  `none` = unknown. -/
@[inline] def proofPW (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (a : Expr) : Option PropWhen :=
  proofPWGo find? findTable? a []

/-- Is the datum "always zero" — the sort is `Prop` at every
valuation? -/
@[inline] def PropWhen.isProp : PropWhen → Bool
  | .ifAllZero [] => true
  | _ => false

/-- **Definitely not a proof** (the no arm): the datum is known and is
not always-zero. -/
def notProofFast (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (a : Expr) : Bool :=
  match proofPW find? findTable? a with
  | some pw => !pw.isProp
  | none => false

/-- **Definitely a proof** (the yes arm): the datum is known and
always-zero. -/
def isProofFast (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (a : Expr) : Bool :=
  match proofPW find? findTable? a with
  | some pw => pw.isProp
  | none => false

/-- **Definitely a proposition**: the type's datum is known and always-zero. -/
def isPropFast (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) (T : Expr) : Bool :=
  match typeSortPW find? findTable? T with
  | some pw => pw.isProp
  | none => false

/-! ## What inference can add

Where a proof's head has no answer, a run of the checker can supply what is missing: the sort of
a constant's stored type, at the constant's own level parameters, or the levels of a projection's
structure.  The head is the term's through its λs, `let`s and applications, as in `proofPW`. -/

/-- The head a term's proof-ness is read off. -/
def proofHead : Expr → Expr
  | .lam _ b => proofHead b
  | .letE _ _ b => proofHead b
  | .app f _ => proofHead f
  | h => h

/-- What is missing at a head. -/
inductive HeadQuery where
  /-- The sort of the stored type of the constant `cv`, used at the levels `us`. -/
  | sortOf (cv : ConstantVal) (us : List Level)
  /-- The levels at which `e` is in the structure `S`; the datum `pw` of the field projected from
  it is over the structure's level parameters. -/
  | levelsOf (e : Expr) (S : Name) (tbl : ProjTable) (pw : PropWhen)

/-- **The question at a head**; none at a projection out of a term with loose bound variables,
which has no inferred type. -/
def headQuery (find? : Name → Option ConstantInfo) (findTable? : Name → Option ProjTable) :
    Expr → Option HeadQuery
  | .const c us =>
    match find? c with
    | some ci =>
      if us.length = ci.toConstantVal.levelParams.length then some (.sortOf ci.toConstantVal us)
      else none
    | none => none
  | .proj S i e =>
    if e.looseBVarsBounded 0 then
      match findTable? S with
      | some tbl =>
        if i < tbl.numFields then
          (fieldSortPW find? findTable? S tbl i).map (.levelsOf e S tbl)
        else none
      | none => none
    else none
  | _ => none

end ConLeche

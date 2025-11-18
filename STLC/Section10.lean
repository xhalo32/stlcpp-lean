import Mathlib.Tactic
import Mathlib.Data.PFun

/-
# Definition 6.5.1: Terms and Types of STLC + 𝟚
-/
inductive Ty where
  | Boolean
  | Arrow (dom cod : Ty)
deriving Repr

inductive Term where
  -- Core STLC
  | Abs (name : String) (ty : Ty) (body : Term)
  | App (t₁ : Term) (t₂ : Term)
  | Var (name : String)
  -- Booleans
  | True
  | False
  | Ite (cond : Term) (if_true : Term) (if_false : Term)
deriving Repr

namespace Term

inductive Value : Term → Prop where
  | Abs : ∀ {x} {T} {t}, Value (.Abs x T t)
  | False : Value False
  | True : Value True

def subst (x : String) (s : Term) (t : Term) :=
  match t with
  | Var y => if x = y then s else t
  | Abs y T t₁ => if x = y then t else Abs y T (subst x s t₁)
  | App t₁ t₂ => App (subst x s t₁) (subst x s t₂)

  | Ite t₁ t₂ t₃ => Ite (subst x s t₁) (subst x s t₂) (subst x s t₃)

  -- Values etc.
  | t => t

notation:60 "[" x "↦" s "]" t:61 => subst x s t

#eval ["x" ↦ (Var "y")] (Var "x") -- Var "y"

-- Side note: The following inductive proposition can also be used for substitution.

-- inductive Subst (x : String) (s : Term) : Term → Term → Prop where
--   | Var1 : Subst x s (Var x) s
--   | Var2 : ∀ y ≠ x, Subst x s (Var y) (Var y)

--   | Abs1 : ∀ {t₁} {T}, Subst x s (Abs x T t₁) (Abs x T t₁)
--   | Abs2 : ∀ {t₁ t₁'} {T}, ∀ y ≠ x,
--     Subst x s t₁ t₁' →
--     -----------------------------------
--     Subst x s (Abs y T t₁) (Abs y T t₁')

--   | App : ∀ {t₁ t₁' t₂ t₂'},
--     Subst x s t₁ t₁' →
--     Subst x s t₂ t₂' →
--     ---------------------------------
--     Subst x s (App t₁ t₂) (App t₁' t₂')

inductive Step : Term → Term → Prop where
  | AppAbs : ∀ x T₂ t₁ v₂,
    Value v₂ →
    ----------------------------------------
    Step (App (Abs x T₂ t₁) v₂) ([x ↦ v₂] t₁)
  | App1 : ∀ t₁ t₁' t₂,
    Step t₁ t₁' →
    ----------------------------
    Step (App t₁ t₂) (App t₁' t₂)
  | App2 : ∀ v₁ t₂ t₂',
    Value v₁ →
    Step t₂ t₂' →
    ----------------------------
    Step (App v₁ t₂) (App v₁ t₂')

  -- Booleans
  | IteTrue : ∀ t₁ t₂,
    -----------------------
    Step (Ite True t₁ t₂) t₁
  | IteFalse : ∀ t₁ t₂,
    ------------------------
    Step (Ite False t₁ t₂) t₂
  | Ite : ∀ t₁ t₁' t₂ t₃,
    Step t₁ t₁' →
    ---------------------------------
    Step (Ite t₁ t₂ t₃) (Ite t₁' t₂ t₃)

notation:50 t " ⟶ " t' => Step t t'

-- Some examples
example : Value False := Value.False

example : Value (Abs "x" .Boolean (Var "x")) := Value.Abs

example (h : Value t) : t = False ∨ t = True ∨ ∃ x T t₁, t = Abs x T t₁ := by
  cases h with
  | True =>
    -- ⊢ True = False ∨ True = True ∨ ∃ x T t₁, True = Abs x T t₁
    -- Which holds as the middle disjunct is true
    right
    left
    rfl
  | False =>
    -- ⊢ False = False ∨ False = True ∨ ∃ x T t₁, False = Abs x T t₁
    left
    rfl
  | @Abs y U t =>
    /-
    y : String
    U : Ty
    t : Term
    ⊢ Abs y U t = False ∨ Abs y U t = True ∨ ∃ x T t₁, Abs y U t = Abs x T t₁
    -/
    -- This is true because we can use `x = y` `T = U` and `t₁ = t` to prove the ∃
    right
    right
    exact ⟨y, U, t, rfl⟩

end Term

-- A partial map from variable names to types
abbrev Context := String →. Ty

namespace Context

def update (ctx : Context) (v : String) (ty : Ty) : Context :=
  fun s => if s = v then pure ty else ctx s

@[simp]
lemma mem_update {x} {T} {Γ : Context} : T ∈ Γ.update x T x := by
  unfold Context.update
  simp only [↓reduceIte, Part.pure_eq_some, Part.mem_some_iff]

lemma mem_update' {x} {T U} {Γ : Context} (h : T ∈ Γ.update x U x) : T = U := by
  unfold Context.update at h
  split at h
  · simp only [Part.pure_eq_some, Part.mem_some_iff] at h
    exact h
  · contradiction

lemma mem_update'' {x y} {T U} {Γ : Context} (hxy : y ≠ x) (h : T ∈ Γ.update x U y) : T ∈ Γ y := by
  unfold Context.update at h
  simp only [hxy, ↓reduceIte] at h
  exact h

def empty : Context := fun _ => Part.none

instance instEmptyCollection : EmptyCollection Context where
  emptyCollection := empty

#check (∅ : Context)

notation:51 x " ∷ " T:52 => update ∅ x T

@[simp]
lemma empty_apply {y} : (∅ : Context) y = .none := by
  rfl

-- The first context is "included" in the second context
def IncludedIn (Γ Γ' : Context) : Prop :=
  ∀ x T, T ∈ Γ x → T ∈ Γ' x

instance : HasSubset Context := ⟨IncludedIn⟩

example : ∅ ⊆ update ∅ "x" .Boolean := by
  intro x T h
  simp at h

lemma includedin_update {Γ Γ' : Context} {x} {T} (hg : Γ ⊆ Γ') : (Γ.update x T) ⊆ (Γ'.update x T) := by
  intro y ty yh
  simp [update] at *
  by_cases y = x
  · simp_all
  · simp_all
    apply hg
    exact yh

lemma update_update {Γ : Context} {x} {T U} : ((Γ.update x U).update x T) = Γ.update x T := by
  unfold update
  simp_all

lemma update_comm {Γ : Context} {x y} {T U} (hxy : x ≠ y) : ((Γ.update y U).update x T) = ((Γ.update x T).update y U) := by
  unfold update
  have : ∀ s, (if s = x then pure T else if s = y then pure U else Γ s) =
  if s = y then pure U else if s = x then pure T else Γ s := by
    intro s
    rw [ite_ite_comm]
    simp_all only [ne_eq, not_false_eq_true, implies_true]
  simp_all only [ne_eq, Part.pure_eq_some]

end Context

namespace Term

/--
# Definition 6.5.4: Hypothetical Typing Judgment
-/
inductive HasType : Context → Term → Ty → Prop where
  | Var : ∀ Γ x T,
    T ∈ Γ x →
    -------------------
    HasType Γ (Var x) T
  | Abs : ∀ Γ x T₁ T₂ t₁,
    HasType (Γ.update x T₁) t₁ T₂ →
    -------------------------------------
    HasType Γ (Abs x T₁ t₁) (.Arrow T₁ T₂)
  | App : ∀ Γ t₁ t₂ T T₂,
    HasType Γ t₁ (.Arrow T₂ T) →
    HasType Γ t₂ T₂ →
    -----------------------
    HasType Γ (App t₁ t₂) T

  -- Booleans
  | True : HasType Γ True .Boolean
  | False : HasType Γ False .Boolean
  | Ite :
    HasType Γ t₁ .Boolean →
    HasType Γ t₂ T →
    HasType Γ t₃ T →
    -------------------------
    HasType Γ (Ite t₁ t₂ t₃) T

notation:50 Γ:51 " ⊢ " t:52 " ∷ " T => HasType Γ t T

/-
# Example 6.5.5
-/
example : "x" ∷ .Boolean ⊢ (Var "x") ∷ .Boolean := by
  apply HasType.Var
  exact Context.mem_update

example : ∅ ⊢ (Abs "x" .Boolean (Var "x")) ∷ .Arrow .Boolean .Boolean := by
  apply HasType.Abs
  apply HasType.Var
  exact Context.mem_update


lemma abs_not_boolean {x} {T} {t₁} : ¬ ∅ ⊢ Abs x T t₁ ∷ .Boolean := by
  intro h
  nomatch h

lemma canonical_abs {t T₁ T₂} (h : ∅ ⊢ t ∷ .Arrow T₁ T₂) (ht : Value t) : ∃ x t₁, t = Abs x T₁ t₁ := by
  cases ht with
  | @Abs x T t₁ =>
    cases h
    use x
    use t₁
  | True | False =>
    nomatch h

lemma canonical_bool {t} (h : ∅ ⊢ t ∷ .Boolean) (ht : Value t) : t = True ∨ t = False := by
  cases ht with
  | @Abs x T t₁ =>
    cases h
  | True | False =>
    tauto

/-
# Theorem: Progress
-/
theorem progress {t} {T} (h : ∅ ⊢ t ∷ T) : Value t ∨ ∃ t', t ⟶ t' := by
  rw [Context.instEmptyCollection] at h -- due to some weird bug in Lean, this is required for termination
  cases h with
  | @Var _ x _ h =>
    -- A variable cannot be well-typed in the empty context
    cases h
    contradiction
  -- Abstractions, True and False are values
  | Abs | True | False => tauto
  | @App _ t₁ t₂ _ T₂ h₁ h₂ =>
    -- Application is never a value, so it must be reducible
    right
    -- For applications, we need to analyze whether t₁ and t₂ are values which can be done inductively

    have t1h := canonical_abs h₁
    apply progress at h₁ -- use `progress` to get the induction hypothesis
    cases h₁ with
    | inl h1 =>
      -- t₁ is value
      obtain ⟨x, t₁', rfl⟩ := t1h h1
      apply progress at h₂
      cases h₂ with
      | inl h2 =>
        use ?_
        exact Step.AppAbs _ _ _ _ h2
      | inr h2 =>
        obtain ⟨t2', h2⟩ := h2
        use ?_
        exact Step.App2 _ _ _ Value.Abs h2
    | inr h1 =>
      -- t₁ is not value, but can step
      obtain ⟨t1', h1⟩ := h1
      use ?_
      exact Step.App1 _ _ _ h1
  | @Ite _ t₁ t₂ _ t₃ h₁ h₂ h₃ =>
    -- If-then-else is never a value, so it must be reducible
    right
    -- As with applications, with if-then-else we need to analyze whether the condition t₁ is a value
    have t1h := canonical_bool h₁
    apply progress at h₁
    cases h₁ with
    | inl h1 =>
      -- t₁ is value
      cases t1h h1
      · subst t₁
        use ?_
        exact Step.IteTrue ..
      · subst t₁
        use ?_
        exact Step.IteFalse ..
    | inr h1 =>
      -- t₁ is not value, but can step
      obtain ⟨t₁', h1⟩ := h1
      use ?_
      exact Step.Ite _ _ _ _ h1

/-
# Lemma: Weakening
-/
lemma weakening {Γ Γ'} {t} {T} (hg : Γ ⊆ Γ') (h : Γ ⊢ t ∷ T) : Γ' ⊢ t ∷ T := by
  induction h generalizing Γ' with
  | Var | True | False => tauto
  | Abs Γ x T₁ T₂ t₁ h ih =>
    apply HasType.Abs
    apply ih
    exact Context.includedin_update hg
  | App Γ t₁ t₂ T T₁ h₁ h₂ ih1 ih2 =>
    apply HasType.App
    · exact ih1 hg
    · exact ih2 hg
  | @Ite Γ t₁ t₂ T t₃ h1 h2 h3 ih1 ih2 ih3 =>
    apply HasType.Ite
    · exact ih1 hg
    · exact ih2 hg
    · exact ih3 hg

/-
# Lemma: Substitution
-/
lemma substitution {Γ} {x} {v t} {U T} (ht : Γ.update x U ⊢ t ∷ T) (h : ∅ ⊢ v ∷ U)
  : Γ ⊢ [x ↦ v] t ∷ T := by
  cases ht with
  | True | False =>
    tauto
  | Var _ y _ ht =>
    unfold subst
    split
    · subst y
      obtain rfl := Context.mem_update' ht
      apply weakening _ h
      intro y ty yh
      simp only [Context.empty_apply, ← Part.eq_some_iff, Part.none_ne_some] at yh
    · apply HasType.Var
      apply Context.mem_update'' (by tauto) at ht
      exact ht
  | Abs _ y T₁ T₂ t₁ h1 =>
    unfold subst
    split
    · subst y
      apply HasType.Abs
      apply weakening _ h1
      rw [Context.update_update]
      tauto
    · apply HasType.Abs
      apply substitution _ h -- use `substitution` to get the induction hypothesis
      rw [Context.update_comm (by assumption)]
      exact h1
  | App _ t₁ t₂ _ T₂ h1 h2 =>
    unfold subst
    apply HasType.App
    · apply substitution h1 h
    · apply substitution h2 h
  | @Ite _ t₁ t₂ _ t₃ h1 h2 h3 =>
    unfold subst
    apply HasType.Ite
    · apply substitution h1 h
    · apply substitution h2 h
    · apply substitution h3 h

/-
# Theorem: Preservation
-/
theorem preservation {t t'} {T} (h : ∅ ⊢ t ∷ T) (ht : t ⟶ t') : ∅ ⊢ t' ∷ T := by
  cases h with
  | Var | Abs | True | False =>
    -- Variables and abstractions cannot step
    nomatch ht
  | App _ t₁ t₂ T T₂ h1 h2 =>
    cases ht with
    | App1 _ t₁' _ h =>
      apply HasType.App
      · exact preservation h1 h -- use `preservation` to get the induction hypothesis
      · exact h2
    | App2 _ _ t₂' _ h =>
      apply HasType.App
      · exact h1
      · exact preservation h2 h
    | AppAbs x₀ T₀ t₀ _ ht2 =>
      cases h1
      -- h1 must come from Abs rule
      case Abs h1 =>
        exact substitution h1 h2
  | @Ite _ t₁ t₂ _ t₃ h1 h2 h3 =>
    cases ht with
    | IteTrue | IteFalse => assumption
    | Ite _ t₁' _ _ h =>
      apply HasType.Ite
      · exact preservation h1 h
      · exact h2
      · exact h3

end Term

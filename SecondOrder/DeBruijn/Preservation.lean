import SecondOrder.DeBruijn.Lemmas
import SecondOrder.DeBruijn.Step
import SecondOrder.DeBruijn.HasKind

open HasType Term Step
open scoped Context2

theorem substitution (h1 : (Δ, [T₂]) ⊢ t₁ : T) (h2 : (Δ, []) ⊢ t₂ : T₂)
  : (Δ, []) ⊢ ([0 ↦ t₂]t₁) : T := by
  induction t₁ with
  | var name =>
    unfold subst
    cases h1 with
    | var x h1 =>
      split
      · subst name
        simp at h1
        grind
        -- subst T
        -- apply weakening _ h2
        -- simp
      · apply HasType.var
        simp at h1
        grind
  | abs T body ih => sorry
  | app t₁ t₂ t₁_ih t₂_ih => sorry
  | tapp t₁ T ih => sorry
  | tabs body ih => sorry

theorem substitution2 (h1 : (⇑Δ, Γ) ⊢ t₁ : T) (h2 : Δ ⊢ T₂ ∷ .type)
  : (Δ, Γ) ⊢ ([0 ↦' T₂]t₁) : T := by
  induction t₁ generalizing Γ with
  | var name =>
    unfold subst_ty
    cases h1 with
    | var x h1 =>
      exact HasType.var _ h1
  | abs T body ih => sorry
  | app t₁ t₂ t₁_ih t₂_ih => sorry
  | tapp t₁ T ih => sorry
  | tabs body ih =>
    unfold subst_ty
    cases h1 with
    | abst2 t₁ T₂' h =>
      apply abst2
      simp
      sorry

theorem preservation (h : (0, []) ⊢ t : T) (ht : t ⟶ t') : (0, []) ⊢ t' : T := by
  cases h with
  | var | abst | abst2 =>
    nomatch ht
  | @appl Δ' Γ' t₁ t₂ T₁ T₂ h1 h2 =>
    cases ht with
    | appAbs t₁ t₂ T₁ =>
      cases h1 with
      | abst t₁ T₁ T₂ h1 h1' =>
        exact substitution h1' h2
    | app1 t₁ t₁' t₂ h =>
      apply appl
      · exact preservation h1 h
      · exact h2
    | app2 t₁ t₂ t₂' h =>
      apply appl
      · exact h1
      · exact preservation h2 h
  | appl2 t₁ T₁ T₁' T₂ h1 h2 h3 =>
    cases ht with
    | tappTabs t₁ T =>
      · cases h3 with
      | abst2 t₁ T₂ h =>
        simp at h
        -- from h2 we should get [0 ↦' T₂]t₁ : T
        sorry
    | tapp1 t₁ t₁' T h => sorry
  -- induction ht with
  -- | appAbs t₁ t₂ T₂ =>
  --   cases h with
  --   | appl t₁ t₂ T T₂' h1 h2 =>
  --     cases h1
  --     apply substitution
  --     assumption
  -- | app1 t₁ t₁' t₂ h ih => sorry
  -- | app2 t₁ t₂ t₂' h ih => sorry
  -- | tappTabs t₁ T => sorry
  -- | tapp1 t₁ t₁' T h ih => sorry

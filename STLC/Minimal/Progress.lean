import STLC.Minimal.HasType
import STLC.Minimal.Step

open Term.HasType
open Term Step

theorem progress {t T} (h : ∅ ⊢ t ∷ T) : t.Value ∨ ∃ t', t ⟶ t' := by
  cases h with
  | var Γ x T _ =>
    simp_all
  | abs Γ x T₁ T₂ t₁ _ | tabs Γ X T₂ t₁ so _ _ =>
    simp
  | app Γ t₁ t₂ T T₂ h₁ h₂ =>
    right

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
        exact .appAbs _ _ _ _ h2
      | inr h2 =>
        obtain ⟨t2', h2⟩ := h2
        use ?_
        refine .app2 _ _ _ ?_ h2
        simp
    | inr h1 =>
      -- t₁ is not value, but can step
      obtain ⟨t1', h1⟩ := h1
      use ?_
      exact .app1 _ _ _ h1

  | tapp Γ t₁ X T₁ T₁' T₂ so h h₁ =>
    right

    have t1h := canonical_tabs h₁
    apply progress at h₁
    cases h₁ with
    | inl h1 =>
      obtain ⟨x, t₁', rfl⟩ := t1h h1
      use ?_
      exact .tappTabs ..
    | inr h1 =>
      obtain ⟨t1', h1⟩ := h1
      use ?_
      exact .tapp1 _ _ _ h1

import SecondOrder.DeBruijn.HasType
import SecondOrder.DeBruijn.Step

open HasType Term Step

theorem progress (h : HasType 0 [] t T) : t.Value ∨ ∃ t', t ⟶ t' := by
  cases h with
  | var i h =>
    simp at h
  | abst t₁ T₁ T₂ h1 h2 =>
    simp
  | appl t₁ t₂ T T₂ h1 h2 =>
    have ih1 := progress h1
    -- have ih2 := progress h2 -- not needed as t2 never needs to be a value
    apply canonical_abs at h1
    right
    cases ih1 with
    | inl ih1 =>
      obtain ⟨T₁, t₁, rfl⟩ := h1 ih1
      exact ⟨_, appAbs⟩
    | inr ih1 =>
      obtain ⟨t₁', ih1⟩ := ih1
      exact ⟨_, app1 ih1⟩
  | abst2 t₁ T₂ h =>
    simp
  | appl2 t₁ T₁ T₁' T₂ h1 h2 h3 =>
    have ih1 := progress h3
    apply canonical_tabs at h3
    right
    cases ih1 with
    | inl ih1 =>
      obtain ⟨t₁, rfl⟩ := h3 ih1
      exact ⟨_, tappTabs⟩
    | inr ih1 =>
      obtain ⟨t₁', ih1⟩ := ih1
      exact ⟨_, tapp1 ih1⟩

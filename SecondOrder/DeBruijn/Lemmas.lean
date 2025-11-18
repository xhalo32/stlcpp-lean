import SecondOrder.DeBruijn.HasType
import SecondOrder.DeBruijn.Term

open HasType

open scoped Term

-- This should be in Mathlib or similar
lemma List.map_prefix_map {f : α → β} (h : l1 <+: l2) : f <$> l1 <+: f <$> l2 := by
  rw [List.prefix_iff_getElem?] at *
  intro i hi
  simp at hi
  specialize h i hi
  simp
  refine ⟨_, h, rfl⟩

lemma weakening (hg : Γ <+: Γ') (h : HasType Δ Γ t T) : HasType Δ Γ' t T := by
  induction h generalizing Γ' with
  | @var Γ'' _ _ x h =>
    apply var
    simp
    simp at h
    rw [List.getElem?_eq_some_iff] at h
    obtain ⟨h, rfl⟩ := h
    rw [List.prefix_iff_getElem?] at hg
    exact hg x h
  | abst t₁ T₁ T₂ h1 h2 ih =>
    apply abst _ _ _ h1
    apply ih
    simp [hg]
  | appl t₁ t₂ T T₂ h1 h2 h1_ih h2_ih =>
    apply appl <;> tauto
  | abst2 t₁ T₂ h ih =>
    apply abst2
    apply ih
    apply List.map_prefix_map hg
  | appl2 t₁ T₁ T₁' T₂ h1 h2 h3 ih =>
    apply appl2 <;> tauto

-- lemma substitution (ht : HasType Δ (Γ.push U) t T)
--   (h : HasType Δ ∅ v U)
--   : HasType Δ Γ ([x ↦ v] t) T := by
--   sorry

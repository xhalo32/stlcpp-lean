import STLC.Minimal.HasType

namespace Term.HasType

-- TODO consistent non-shadowing superset
lemma weakening {Γ Γ' t T} (hg : Γ ⊆ Γ') (h : Γ ⊢ t ∷ T) : Γ' ⊢ t ∷ T := by
  induction h generalizing Γ' with
  | var => tauto
  | abs Γ x T₁ T₂ t₁ h ih =>
    apply abs
    apply ih
    grind
  | app Γ t₁ t₂ T T₁ h₁ h₂ ih1 ih2 =>
    apply app
    · exact ih1 hg
    · exact ih2 hg
  | tabs Γ X T₂ t₁ so hX _ ih =>
    apply tabs

    apply ih
  | tapp Γ t₁ X T₁ T₁' T₂ so _ _ _ => sorry

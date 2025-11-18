import STLC.Minimal.Term

namespace Term

inductive Step : Term → Term → Prop where
  | appAbs : ∀ x T₂ t₁ v₂,
    Value v₂ →
    ----------------------------------------
    Step (app (abs x T₂ t₁) v₂) ([x ↦ v₂] t₁)
  | app1 : ∀ t₁ t₁' t₂,
    Step t₁ t₁' →
    ----------------------------
    Step (app t₁ t₂) (app t₁' t₂)
  | app2 : ∀ v₁ t₂ t₂',
    IsAbs v₁ →
    Step t₂ t₂' →
    ----------------------------
    Step (app v₁ t₂) (app v₁ t₂')

  | tappTabs : ∀ X T t₁ so,
    ----------------------------------------
    Step (tapp (tabs X so t₁) T) ([X ↦' T] t₁)
  | tapp1 : ∀ t₁ t₁' T,
    Step t₁ t₁' →
    ----------------------------
    Step (tapp t₁ T) (tapp t₁' T)

notation:50 t " ⟶ " t' => Step t t'

open Step

-- Some examples
example : tapp (tabs "X" .type (abs "x" (.tvar "X") (var "x"))) (.tvar "Y")
    ⟶ abs "x" (.tvar "Y") (var "x") := by
  apply tappTabs

example : tapp (tabs "X" .type (abs "x" (.tvar "X") (tabs "X" .type (var "x")))) (.tvar "Y")
    ⟶ abs "x" (.tvar "Y") (tabs "X" .type (var "x")) := by
  apply tappTabs


def step (t : Term) : Part Term := match t with
| app t₁ t₂ =>
  match t₁, decide <| t₂.Value with
  | abs x _T₂ t₁, true => .some ([x ↦ t₂] t₁) -- appAbs
  | abs _ _ _, false => (app t₁ ·) <$> step t₂ -- app2
  | _, _ => (app · t₂) <$> step t₁ -- app1
| tapp (tabs X _so t₁) T => .some ([X ↦' T] t₁)
| _ => .none

@[simp]
theorem Step.not_step_abs {x T t₁ t'} : ¬ abs x T t₁ ⟶ t' := by
  intro h
  nomatch h

/--
`step` as a function is equivalent with the ⟶ relation.
-/
theorem step.spec {t t'} (h : t ⟶ t') : step t = .some t' := by
  induction h with
  | appAbs x T₂ t₁ v₂ hv =>
    cases hv with
    | inl hv =>
      obtain ⟨x, T, t₁, rfl⟩ := hv
      simp [step]
    | inr hv =>
      obtain ⟨X, so, t₂, rfl⟩ := hv
      simp [step]
  | app1 t₁ t₁' t₂ _ ih =>
    simp [step]
    split
    · simp [step] at ih
    · simp [step] at ih
    · simp_all
  | app2 v₁ t₂ t₂' hv₁ _ ih =>
    obtain ⟨x, T, t₁, rfl⟩ := hv₁
    simp [step]
    split
    · simp_all
      sorry
    · simp_all
    · simp_all
  | tappTabs X T t₁ so =>
    simp [step]
  | tapp1 t₁ t₁' T _ _ => sorry

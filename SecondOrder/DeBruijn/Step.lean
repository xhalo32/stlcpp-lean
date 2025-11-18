import SecondOrder.DeBruijn.Subst

namespace Term

/--
As we use De Bruijn indices, we allow reducing subterms.

TODO Church-Rosser
-/
inductive Step : Term → Term → Prop where
  | appAbs (t₁ t₂ T₂) :
    -------------------------------------------------
    -- Step (app (abs T₂ t₁) t₂) (unshift <| [0 ↦ t₂] t₁) -- this is wrong because t₂ may have a free 0
    Step (app (abs T₂ t₁) t₂) ([0 ↦ t₂] t₁)

  | app1 (t₁ t₁' t₂) :
    (h : Step t₁ t₁') →
    ----------------------------
    Step (app t₁ t₂) (app t₁' t₂)

  | app2 (t₁ t₂ t₂') :
    (h : Step t₂ t₂') →
    ----------------------------
    Step (app t₁ t₂) (app t₁ t₂')

  | tappTabs (t₁ T) :
    --------------------------------------
    Step (tapp (tabs t₁) T) ([0 ↦' T] t₁)

  | tapp1 (t₁ t₁' T) :
    (h : Step t₁ t₁') →
    ----------------------------
    Step (tapp t₁ T) (tapp t₁' T)

notation:50 t " ⟶ " t' => Step t t'

open Step

-- Some examples
example : tapp (tabs (abs (.tvar 0) (var 0))) (.tvar 1)
    ⟶ abs (.tvar 1) (var 0) := by
  apply tappTabs

example : tapp (tabs (abs (.tvar 0) (tabs (var 0)))) (.tvar 1)
    ⟶ abs (.tvar 1) (tabs (var 0)) := by
  apply tappTabs

def step (t : Term) : Option Term := match t with
| app t₁ t₂ =>
  match t₁, decide <| t₂.Value with
  | abs _T₂ t₁, true => some ([0 ↦ t₂] t₁) -- appAbs
  | abs .., false => (app t₁ ·) <$> step t₂ -- app2
  | _, _ => (app · t₂) <$> step t₁ -- app1
| tapp (tabs t₁) T => some ([0 ↦' T] t₁)
| t => if t.Value then t else none

@[simp]
theorem Step.not_step_abs : ¬ abs T t₁ ⟶ t' := by
  intro h
  nomatch h

@[simp]
theorem Step.not_step_tabs : ¬ tabs t₁ ⟶ t' := by
  intro h
  nomatch h

-- #eval (step (abs (.tvar 0) <| var 0)).unwrap
-- theorem Term.instDecidableStep.extracted_5 : ¬(abs T body).app t₂' = [0 ↦ t₂]body := sorry

@[simp]
theorem Step.not_step_value (h : t.Value) : ¬ t ⟶ t' := by
  unfold Value at h
  aesop

@[simp]
theorem Step.not_step_self : ¬ t ⟶ t := by
  intro h
  induction t with
  | var name => tauto
  | abs T body ih => tauto
  | tabs body ih => tauto
  | app t₁ t₂ t₁_ih t₂_ih =>
    sorry
  | tapp t₁ T ih =>
    sorry

instance (t t') : Decidable (t ⟶ t') := match t with
| .var name => by
  apply isFalse
  tauto
| .abs T body => by
  apply isFalse
  tauto
| .tabs body => by
  apply isFalse
  tauto
| .app t₁ t₂ => by
  match t₁ with
  | .abs T body =>
    by_cases h : t' = [0 ↦ t₂] body
    · rw [h]
      apply isTrue
      apply appAbs
    · apply isFalse
      contrapose! h
      cases h
      repeat sorry
  | _ => sorry
| .tapp t₁ T =>
  sorry

-- theorem Step.decide

/-
`step` as a function is equivalent with the ⟶ relation.

This is more tricky as the ⟶ allows reducing subterms out of order.

But this doesn't work because we don't know if the term is typable, so this is just a bad version of progress.
-/
-- theorem step_sound (h : step t = .some t') (h2 : t ≠ t') : t ⟶ t' := by
--   induction t with
--   | var name =>
--     simp [step, Value, IsAbs, IsTabs] at h
--   | abs T body ih =>
--     simp [step, Value, IsAbs] at h
--     contradiction
--   | app t₁ t₂ t₁_ih t₂_ih =>
--     simp [step] at h
--     split at h
--     · simp at h
--       rw [← h]
--       apply appAbs
--     · have : step_value
--       -- ex : ∃ t₂', t₂.step = .some t₂'

--       specialize t₂_ih sorry sorry
--       apply app2 at t₂_ih

--   | tapp t₁ T ih => sorry
--   | tabs body ih => sorry

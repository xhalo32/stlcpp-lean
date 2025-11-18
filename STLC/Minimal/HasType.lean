import STLC.Minimal.Term
import STLC.Minimal.Ty
import STLC.Minimal.Context

namespace Term

/--
# Hypothetical Typing Judgment

See p. 79 of https://www.cse.chalmers.se/research/group/logic/TypesSS05/Extra/lectnotes_vol1.pdf
-/
inductive HasType : Context → Term → Ty → Prop where
  -- STLC core
  | var : ∀ Γ x T,
    (x, .inl T) ∈ Γ →
    -------------------
    HasType Γ (var x) T

  | abs : ∀ Γ x T₁ T₂ t₁,
    HasType (Γ.push_ty x T₁) t₁ T₂ →
    -- Probably should also have that T₁ ≠ .type to make the rules computational/directed
    -------------------------------------
    HasType Γ (abs x T₁ t₁) (.arrow T₁ T₂)

  | app : ∀ Γ t₁ t₂ T T₂,
    HasType Γ t₁ (.arrow T₂ T) →
    HasType Γ t₂ T₂ →
    -----------------------
    HasType Γ (app t₁ t₂) T

  -- System F core
  | tabs : ∀ Γ X T₂ t₁ so,
    -- To avoid shadowing type variables which might lead to captures,
    -- we must maintain an unambiguous context of fresh type variables
    (X, Sum.inr .type) ∉ Γ → -- This says that the type variable X ∉ FV(Γ)
    HasType (Γ.push_so X so) t₁ T₂ →
    -------------------------------------
    HasType Γ (tabs X so t₁) (.all X so T₂)
    -- A more general version of tabs would allow another variable to be used in the ∀-type

  | tapp : ∀ Γ t₁ X T₁ T₁' T₂ so,
    Ty.Subst X T₂ T₁ T₁' → -- Substituting X for T₂ in T₁ yields T₁'
    HasType Γ t₁ (.all X so T₁) →
    ------------------------
    HasType Γ (tapp t₁ T₂) T₁'

namespace HasType

notation:50 Γ:51 " ⊢ " t:53 " ∷ " T => HasType Γ t T

lemma canonical_abs {t T₁ T₂} (h : ∅ ⊢ t ∷ .arrow T₁ T₂) (ht : Value t) :
    ∃ x t₁, t = .abs x T₁ t₁ := by
  cases ht with
  | inl ht =>
    obtain ⟨x, T, t₁, rfl⟩ := ht
    cases h
    simp
  | inr ht =>
    obtain ⟨X, so, t₁, rfl⟩ := ht
    nomatch h

lemma canonical_tabs {t X T₁ so} (h : ∅ ⊢ t ∷ .all X so T₁) (ht : Value t) :
    ∃ t₁, t = .tabs X so t₁ := by
  cases ht with
  | inl ht =>
    obtain ⟨x, T, t₁, rfl⟩ := ht
    nomatch h
  | inr ht =>
    obtain ⟨X, so, t₁, rfl⟩ := ht
    cases h
    simp

section examples

-- The context list is reversed to make the last thing head of the list.
-- This makes the notation more natural
local notation:50 (priority := 2000) Γ:51 " ⊢ " t:53 " ∷ " T => HasType (List.reverse Γ) t T

example : ["X" type, "x" ∷ .tvar "X"] ⊢ (.var "x") ∷ .tvar "X" := by
  apply HasType.var
  simp

example : ∅ ⊢ .tabs "X" .type (.abs "x" (.tvar "X") (.var "x"))
            ∷ .all "X" .type (.arrow (.tvar "X") (.tvar "X")) := by
  apply tabs
  · simp
  · apply abs
    apply var
    simp

example : ∅ ⊢ .tabs "X" .type (.abs "x" (.tvar "X") (.var "x"))
            ∷ .all "X" .type (.arrow (.tvar "X") (.tvar "X")) := by
  apply tabs
  · simp
  · apply abs
    apply var
    simp

-- def tapp_abs (h : HasType Γ t₁ (.all X T₁)) :
    -- HasType Γ (.tapp (.abs X .type t₁) T₂) T := by
  -- exact tapp _ _ _ _ _ h

example : ["Y" type] ⊢ .tapp (.tabs "X" .type (.abs "x" (.tvar "X") (.var "x"))) (.tvar "Y")
                        ∷ .arrow (.tvar "Y") (.tvar "Y") := by
  apply tapp
  · apply Ty.Subst.arrow
    · apply Ty.Subst.tvar1
    · apply Ty.Subst.tvar1
  · apply tabs
    · simp
    · apply abs
      apply var
      simp
  -- · simp

example : ∅ ⊢ .tabs "X" .type (.tabs "Y" .type (.abs "x" (.tvar "X") (.var "x")))
             ∷ .all "X" .type (.all "Y" .type (.arrow (.tvar "X") (.tvar "X"))) := by
  apply tabs
  · simp
  · apply tabs
    · simp
    · apply abs
      apply var
      simp

-- Demonstrates capture collision, i.e. this should not work.
-- example : ["Y" type] ⊢ tapp (.tabs "X" .type (.tabs "Y" .type (.abs "x" (.tvar "X") (.var "x")))) (.tvar "Y")
--                         ∷ .all "Y" .type (.arrow (.tvar "Y") (.tvar "Y")) := by
--   apply tapp
--   · apply Ty.Subst.all2 (X := "X")
--     · simp
--     · apply Ty.Subst.arrow
--       · apply Ty.Subst.tvar1
--       · apply Ty.Subst.tvar1
--   · apply tabs
--     · simp
--     · apply tabs
--       · simp -- now we have an impossible situation
--         sorry
--       · apply abs
--         apply var
--         simp

example : ¬ ["Y" type] ⊢ .tapp (.tabs "X" .type (.tabs "Y" .type (.abs "x" (.tvar "X") (.var "x")))) (.tvar "Y")
                        ∷ .all "Y" .type (.arrow (.tvar "Y") (.tvar "Y")) := by
  intro h
  cases h with
  | tapp Γ t₁ X T₁ T₁' T₂ so h1 h =>
    cases h with
    | tabs Γ X T₂ t₁ so h2 h =>
      cases h with
      | tabs Γ X T₂ t₁ so h3 h =>
        simp at h3

-- This should not work, because `∀ Y, Y → Y` is not correct, it should be e.g. `∀ Z, Y → Y`.
-- New quantifiers must not shadow context
-- example : ["Y" ∷ .type] ⊢ tapp (.abs "X" .type (.abs "Z" .type (.abs "x" (.tvar "X") (.var "x")))) (.tvar "Y")
--                         ∷ .all "Z" (.arrow (.tvar "Z") (.tvar "Z")) := by
--   apply tapp
--   · apply Ty.Subst.all2 (X := "X")
--     · simp
--     · apply Ty.Subst.arrow
--       · apply Ty.Subst.tvar1
--       · apply Ty.Subst.tvar1
--   · apply tabs
--     · simp
--     · apply tabs -- Z ≠ Y
--       · simp
--       · apply abs
--         apply var
--         simp

-- This should work
-- `fun X, fun Z, fun x : X, x` when applied to the type `Y` should produce `∀ Z, Y → Y`
example : ["Y" type] ⊢ .tapp (.tabs "X" .type (.tabs "Z" .type (.abs "x" (.tvar "X") (.var "x")))) (.tvar "Y")
                        ∷ .all "Z" .type (.arrow (.tvar "Y") (.tvar "Y")) := by
  apply tapp
  · apply Ty.Subst.all2 (X := "X")
    · simp
    · apply Ty.Subst.arrow
      · apply Ty.Subst.tvar1
      · apply Ty.Subst.tvar1
  · apply tabs
    · simp
    · apply tabs
      · simp
      · apply abs
        apply var
        simp

example : ["x" ∷ (.tvar "Y")] ⊢ .tabs "X" .type (.var "x")
  ∷ .all "X" .type (.tvar "Y") := by
  apply tabs
  · simp
  · apply var
    simp

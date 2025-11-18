import SecondOrder.DeBruijn.HasType
import SecondOrder.DeBruijn.Step

open HasType

example : (1, [.tvar 0]) ⊢ (.var 0) ∷ .tvar 0 := by
  apply HasType.var
  simp

example : (0, []) ⊢ .tabs (.abs (.tvar 0) (.var 0))
                ∷ .pi (.arrow (.tvar 0) (.tvar 0)) := by
  apply abst2
  apply abst
  · simp [HasKind.tvar]
  apply var
  simp

example : (0, []) ⊢ .tabs (.abs (.tvar 0) (.var 0))
            ∷ .pi (.arrow (.tvar 0) (.tvar 0)) := by
  apply abst2
  apply abst
  · simp [HasKind.tvar]
  apply var
  simp

example : (2, []) ⊢ .tapp (.tabs (.abs (.tvar 0) (.var 0))) (.tvar 1)
                ∷ .arrow (.tvar 1) (.tvar 1) := by
  apply appl2
  · apply HasKind.tvar
    simp
  · apply Ty.Subst.arrow
    · apply Ty.Subst.tvar1
    · apply Ty.Subst.tvar1
  · apply abst2
    apply abst
    · simp [HasKind.tvar]
    apply var
    simp

example : (0, []) ⊢ .tabs (.tabs (.abs (.tvar 0) (.var 0)))
                ∷ .pi (.pi (.arrow (.tvar 0) (.tvar 0))) := by
  apply abst2
  apply abst2
  apply abst
  · simp [HasKind.tvar]
  apply var
  simp

/--
`(Λ, Λ, λ 0, 0) 0 : ∀ 1 → 1`
-/
example : (1, []) ⊢ .tapp (.tabs (.tabs (.abs (.tvar 0) (.var 0)))) (.tvar 0)
                  ∷ .pi (.arrow (.tvar 0) (.tvar 0)) := by
  apply appl2
  · apply HasKind.tvar
    simp
  · apply Ty.Subst.pi (T₁ := .arrow (.tvar 0) (.tvar 0))
    apply Ty.Subst.arrow <;>
    · apply Ty.Subst.tvar2
      simp
  · apply abst2
    apply abst2
    apply abst
    · simp [HasKind.tvar]
    apply var
    simp

-- `fun X, fun Z, fun x : X, x` when applied to the type `Y` should produce `∀ Z, Y → Y`
example : (1, []) ⊢ .tapp (.tabs (.tabs (.abs (.tvar 1) (.var 0)))) (.tvar 0)
                  ∷ .pi (.arrow (.tvar 1) (.tvar 1)) := by
  apply appl2
  · apply HasKind.tvar
    simp
  · apply Ty.Subst.pi
    apply Ty.Subst.arrow <;>
    · apply Ty.Subst.tvar1
  · apply abst2
    apply abst2
    simp
    apply abst
    · simp [HasKind.tvar]
    apply var
    simp


/--
`Λ, λ 0, Λ, 0 : ∀ 0 → ∀ 1`
-/
example : (0, []) ⊢ (.tabs (.abs (.tvar 0) (.tabs (.var 0))))
                  ∷ .pi (.arrow (.tvar 0) (.pi <| .tvar 1)) := by
  apply abst2
  apply abst
  · simp [HasKind.tvar]
  apply abst2
  apply var
  simp

-- This is derivable in https://min-nguyen.github.io/tex/lambda-calculus/lambda-calculus.pdf but should not be
example : ¬ (0, []) ⊢ (.abs (.tvar 0) (.var 0)) ∷ .arrow (.tvar 0) (.tvar 0) := by
  intro hf
  cases hf with
  | abst hf1 hf2 =>
    cases hf1 with
    | tvar Δ name hf1 =>
      simp at hf1



#eval (Term.app (.tapp (.tabs (.abs (.tvar 0) (.var 0))) (.pi (.arrow (.tvar 0) (.tvar 0)))) (.tabs (.abs (.tvar 0) (.var 0)))).step.bind Term.step

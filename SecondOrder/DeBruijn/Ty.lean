import Mathlib.Tactic

inductive Ty where
  /--
  Type of a type variable
  -/
  | tvar (name : Nat)
  /--
  Type of a lambda abstraction
  -/
  | arrow (dom cod : Ty)
  /--
  Type of a polymorphic/type abstraction, called a Pi-type. Represents a "forall" `∀` in logic
  -/
  | pi (T : Ty)
deriving Repr, DecidableEq

namespace Ty

def shift (k : Nat) (T : Ty) := aux k T 0
where aux (k) (T) (d : Nat) := match T with
| .tvar name => if name >= d then tvar (name + k) else T
| .pi T₁ => pi <| aux k T₁ (d + 1)
| .arrow T₁ T₂ => arrow (aux k T₁ d) (aux k T₂ d)

#eval shift 5 (tvar 0)
#eval shift 5 (pi (tvar 0))
#eval shift 5 (pi (tvar 1))

@[simp]
theorem shift_tvar : shift k (.tvar n) = .tvar (n + k) := by
  unfold shift shift.aux
  simp

def subst (I : Nat) (S : Ty) (T : Ty) :=
  match T with
  | tvar j => if I = j then S else T
  | arrow T₁ T₂ => arrow (subst I S T₁) (subst I S T₂)
  | pi T₁ => pi (subst (I + 1) (shift 1 S) T₁)

#eval subst 0 (tvar 9) (tvar 0)
#eval subst 0 (tvar 9) (pi <| tvar 1)
#eval subst 0 (tvar 9) (pi <| pi <| tvar 2)

scoped notation:60 "[" I " ↦ " S "]" T:61 => subst I S T

/--
Substitution as a relation, but instead of substituting an arbitrary index, we substitute 0.
-/
inductive Subst : Nat → Ty → Ty → Ty → Prop where
  | tvar1 : Subst I S (tvar I) S
  | tvar2 : ∀ I ≠ j, Subst I S (tvar j) (tvar j)

  | pi :
    Subst (I + 1) (shift 1 S) T₁ T₁' →
    -----------------------------------
    Subst I S (pi T₁) (pi T₁')

  | arrow :
    Subst I S T₁ T₁' →
    Subst I S T₂ T₂' →
    ---------------------------------
    Subst I S (arrow T₁ T₂) (arrow T₁' T₂')

notation:60 "[" I " ↦ " S "]" T:61 " = " T' => Subst I S T T'

open Subst in
theorem subst_spec : Subst I S T (subst I S T) := by
  induction T generalizing I S with unfold subst
  | tvar name =>
    split
    · subst I
      apply tvar1
    · apply tvar2
      assumption
  | arrow dom cod dom_ih cod_ih =>
    apply Subst.arrow <;> tauto
  | pi T ih =>
    apply Subst.pi
    tauto

section free_variables

/-- A free occurrence of a type variable name -/
def HasFree (T : Ty) (i : Nat) : Prop := match T with
  | tvar j => j = i
  | arrow T₁ T₂ => T₁.HasFree i ∨ T₂.HasFree i
  | pi T₁ => T₁.HasFree (i + 1)

def decide (T : Ty) (i : Nat) : Decidable (HasFree T i) := match T with
  | tvar name => by
    simp [HasFree]
    exact name.decEq i
  | arrow dom cod => by
    have dom_ih := decide dom i
    have cod_ih := decide cod i
    simp [HasFree]
    exact instDecidableOr
  | pi T => by
    simp [HasFree]
    exact decide T (i + 1)

instance (T i) : Decidable (HasFree T i) := decide T i

#eval HasFree (tvar 0) 0
#eval HasFree (tvar 0) 1
#eval HasFree (pi <| tvar 0) 0
#eval HasFree (pi <| tvar 0) 1
#eval HasFree (pi <| tvar 1) 0
#eval HasFree (pi <| tvar 1) 1

def maxFreeOpt (T : Ty) : Option Nat := match T with
| .tvar name => some name
| .arrow dom cod => do
    match maxFreeOpt dom with
    | none => maxFreeOpt cod
    | some m1 =>
      match maxFreeOpt cod with
      | none => some m1
      | some m2 => some <| max m1 m2
| .pi T₁ => do
  let m ← maxFreeOpt T₁
  if m = 0 then
    none
  else
    some <| m - 1

/--
Returns the successor of the largest free variable. 0 denotes no free variables
-/
def maxFree (T : Ty) : Nat := match T with
| .tvar name => name + 1
| .arrow dom cod => max (maxFree dom) (maxFree cod)
| .pi T₁ => maxFree T₁ - 1

#eval maxFree (tvar 0)
#eval maxFree (tvar 1)
#eval maxFree (pi <| tvar 1)
#eval maxFree (pi <| tvar 2)
#eval maxFree (pi <| arrow (tvar 3) (pi <| tvar 4))

def Closed (T) := ∀ i, ¬ HasFree T i

@[simp]
theorem Closed.arrow {dom cod : Ty} : (arrow dom cod).Closed ↔ dom.Closed ∧ cod.Closed := by
  unfold Closed
  rw [← forall_and]
  conv_lhs => unfold HasFree
  simp

theorem HasFree.le_maxFree (h : HasFree T i) : i + 1 ≤ T.maxFree := by
  induction T generalizing i with
  | tvar name =>
    cases h
    simp [maxFree]
  | arrow dom cod dom_ih cod_ih =>
    unfold maxFree
    cases h with
    | inl h =>
      grind
    | inr h =>
      grind
  | pi T ih =>
    unfold HasFree at h
    apply ih at h
    unfold maxFree
    omega

nonrec theorem HasFree.maxFree (h : maxFree T ≠ 0) : HasFree T (maxFree T - 1) := by
  induction T with
  | tvar name =>
    simp [HasFree, maxFree]
  | arrow dom cod dom_ih cod_ih =>
    simp [HasFree, maxFree] at *
    grind
  | pi T ih =>
    simp [HasFree, maxFree] at *
    grind

theorem maxFree_zero_iff_closed {T} : maxFree T = 0 ↔ Closed T := by
  induction T with
  | tvar name =>
    simp [maxFree]
    unfold Closed
    push_neg
    use name
    simp [HasFree]
  | arrow dom cod dom_ih cod_ih =>
    unfold maxFree
    simp [dom_ih, cod_ih]
  | pi T ih =>
    unfold maxFree
    by_cases h : T.maxFree = 0 ∨ T.maxFree = 1
    · rcases h with (h | h) <;>
      · simp [h]
        unfold Closed
        by_contra! hf
        obtain ⟨i, hf⟩ := hf
        simp [HasFree] at hf
        apply HasFree.le_maxFree at hf
        omega
    · simp at h
      have : T.maxFree - 1 ≠ 0
      · omega
      simp [this]
      unfold Closed
      push_neg
      use (T.maxFree - 2)
      unfold HasFree
      have : T.maxFree - 2 + 1 = T.maxFree - 1
      · omega
      rw [this]
      exact HasFree.maxFree h.1

theorem subst_self_of_closed (hc : Closed T) (h : Subst I S T T') : T = T' := by
  sorry

end free_variables

end Ty

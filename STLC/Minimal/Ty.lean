import Mathlib.Tactic
import STLC.Minimal.So

inductive Ty where
  /--
  Type of a type variable
  -/
  | tvar (name : String)
  /--
  Type of a lambda abstraction
  -/
  | arrow (dom cod : Ty)
  /--
  Type of a polymorphic/type abstraction, called a Pi-type. Represents a "forall" `∀` in logic
  -/
  | pi (name : String) (so : So) (T : Ty)
deriving Repr, DecidableEq

namespace Ty

-- TODO substitution needs to be capture-avoiding
-- unless like with terms, only closed types are used in substitution
-- TODO investigate

def subst (X : String) (S : Ty) (T : Ty) :=
  match T with
  | tvar Y => if X = Y then S else T
  | arrow T₁ T₂ => arrow (subst X S T₁) (subst X S T₂)
  | pi Y so T₁ => if X = Y then T else pi Y so (subst X S T₁)

scoped notation:60 "[" x " ↦ " S "]" T:61 => subst x S T

inductive Subst (X : String) (S : Ty) : Ty → Ty → Prop where
  | tvar1 : Subst X S (tvar X) S
  | tvar2 : ∀ y ≠ X, Subst X S (tvar y) (tvar y)

  /--
  Substitution rule for type abstraction.
  If the variables are the same, no substitution is performed.
  -/
  | pi1 : ∀ {T₁ so}, Subst X S (pi X so T₁) (pi X so T₁)
  /--
  Substitution rule for type abstraction.
  If the variables differ, substitute recursively.
  -/
  | pi2 : ∀ {T₁ T₁' so}, ∀ Y ≠ X,
    Subst X S T₁ T₁' →
    -----------------------------------
    Subst X S (pi Y so T₁) (pi Y so T₁')

  /--
  Substitution rule for arrow types.
  -/
  | arrow : ∀ {T₁ T₁' T₂ T₂'},
    Subst X S T₁ T₁' →
    Subst X S T₂ T₂' →
    ---------------------------------
    Subst X S (arrow T₁ T₂) (arrow T₁' T₂')

/-- A free occurrence of a type variable name -/
def HasFree (T : Ty) (X : String) := match T with
  | tvar Y => X = Y
  | arrow T₁ T₂ => T₁.HasFree X ∨ T₂.HasFree X
  | pi Y _so T₁ => if X = Y then False else T₁.HasFree X

def FVctx (T : Ty) (ctx : Finset String) : Finset String := match T with
  | .tvar name => if name ∈ ctx then ∅ else {name}
  | .pi name _so body => FVctx body (insert name ctx)
  | .arrow T₁ T₂ => FVctx T₁ ctx ∪ FVctx T₂ ctx

@[simp] lemma FVctx.not_mem_self : X ∉ FVctx T {X} := by
  sorry

def FV (t : Ty) := FVctx t ∅

theorem FV.mem_iff_hasFree : X ∈ FV T ↔ HasFree T X := by
  induction T with
  | tvar name =>
    simp [FV, FVctx, HasFree]
  | arrow dom cod dom_ih cod_ih =>
    simp [FV, FVctx, HasFree] at *
    tauto
  | pi name so T ih =>
    simp [FV, FVctx, HasFree] at *
    by_cases X = name
    · simp_all
    tauto
  -- constructor
  -- · intro
  -- sorry

#eval FV (pi "X" .type (.tvar "X"))
#eval FV (pi "X" .type (.tvar "Y"))


def HasBinding (T : Ty) (X : String) := match T with
  | .tvar _name => False
  | .pi name _so body => if name = X then True else HasBinding body X
  | .arrow T₁ T₂ => HasBinding T₁ X ∨ HasBinding T₂ X

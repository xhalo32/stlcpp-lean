import Mathlib.Tactic

import STLC.Minimal.Ty

inductive Term where
  -- STLC core
  | var (name : String)
  | abs (name : String) (T : Ty) (body : Term)
  | app (t₁ t₂ : Term)

  -- System F core
  /--
  A type application is an application of a polymorphic function to a type.
  t₁ must be a polymorphic abstraction, i.e. use `Ty.type`.
  -/
  | tapp (t₁ : Term) (T : Ty)
  /--
  A polymorphic abstraction (not to be confused with a type abstraction).
  Takes in a type and returns a lambda term.
  It's type is the pi type, `Ty.pi`.
  -/
  | tabs (name : String) (so : So) (body : Term)

namespace Term

abbrev IsAbs (t : Term) := ∃ x T t₁, t = abs x T t₁

abbrev IsTabs (t : Term) := ∃ X so t₁, t = tabs X so t₁

abbrev Value (t : Term) := t.IsAbs ∨ t.IsTabs

@[simp] theorem Value.abs {x T t₁} : (abs x T t₁).Value := by
  simp [Value]

@[simp] theorem Value.tabs {X so t₁} : (tabs X so t₁).Value := by
  simp [Value]

instance : Decidable (IsAbs t) :=
match t with
| .abs name T body => .isTrue (by simp)
| .var name => .isFalse (by simp)
| .app t₁ t₂ => .isFalse (by simp)
| .tapp t₁ T => .isFalse (by simp)
| .tabs X so t₁ => .isFalse (by simp)

instance : Decidable (Value t) := match t with
| .abs name T body => .isTrue (by simp)
| .tabs name so body => .isTrue (by simp)
| .var name => .isFalse (by simp)
| .app t₁ t₂ => .isFalse (by simp)
| .tapp t₁ T => .isFalse (by simp)

def subst (x : String) (s : Term) (t : Term) :=
  match t with
  | var y => if x = y then s else t
  | abs y T t₁ => if x = y then t else abs y T (subst x s t₁)
  | app t₁ t₂ => app (subst x s t₁) (subst x s t₂)
  | tapp t₁ T => tapp (subst x s t₁) T
  | tabs y so t₁ => if x = y then t else tabs y so (subst x s t₁)

def subst_ty (X : String) (S : Ty) (t : Term) :=
  match t with
  | var _ => t
  | abs y T t₁ => abs y (Ty.subst X S T) (subst_ty X S t₁)
  | app t₁ t₂ => app (subst_ty X S t₁) (subst_ty X S t₂)
  | tapp t₁ T => tapp (subst_ty X S t₁) T
  | tabs Y so t₁ => if X = Y then t else tabs Y so (subst_ty X S t₁)

scoped notation:60 "[" x " ↦ " s "]" t:61 => subst x s t
scoped notation:60 "[" X " ↦' " S "]" t:61 => subst_ty X S t

-- Example of a closed term
#eval subst_ty "X" (.tvar "Y") (tabs "X" .type (abs "x" (.tvar "X") (var "x")))
-- Example of an open term
#eval subst_ty "X" (.tvar "Y") (tabs "Z" .type (abs "x" (.tvar "X") (var "x")))

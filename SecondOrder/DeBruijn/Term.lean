import Mathlib.Tactic

import SecondOrder.DeBruijn.Ty

inductive Term where
  -- STLC core
  | var (name : Nat)
  | abs (T : Ty) (body : Term)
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
  | tabs (body : Term)
deriving Repr, DecidableEq

namespace Term

abbrev IsAbs (t : Term) := ∃ T t₁, t = abs T t₁

abbrev IsTabs (t : Term) := ∃ t₁, t = tabs t₁

abbrev Value (t : Term) := t.IsAbs ∨ t.IsTabs

variable {T T₁ T₂ : Ty} {t t₁ t₂ : Term}

@[simp] theorem Value.abs : (abs T t₁).Value := by
  simp [Value]

@[simp] theorem Value.tabs : (tabs t₁).Value := by
  simp [Value]

instance : Decidable (IsAbs t) :=
match t with
| abs T body => .isTrue (by simp)
| var name => .isFalse (by simp)
| app t₁ t₂ => .isFalse (by simp)
| tapp t₁ T => .isFalse (by simp)
| tabs t₁ => .isFalse (by simp)

instance : Decidable (Value t) := match t with
| abs T body => .isTrue (by simp)
| tabs body => .isTrue (by simp)
| var name => .isFalse (by simp)
| app t₁ t₂ => .isFalse (by simp)
| tapp t₁ T => .isFalse (by simp)

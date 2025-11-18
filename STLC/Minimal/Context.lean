import STLC.Minimal.Ty

import Mathlib.Data.PFun

/-- A polymorphic typing context

In polymorphic lambda calculus, context is more than just a partial map, it has to preserve order.

This is represented by a list whose head is the last thing on the stack.

Another treatment would be to represent it as a pair of (type variables, context).
-/
abbrev Context := List (String × (Ty ⊕ So))

namespace Context

abbrev push_var (ctx : Context) (x : String) (T : Ty) : Context := (x, .inl T) :: ctx

abbrev push_tvar (ctx : Context) (X : String) (so : So) : Context := (X, .inr so) :: ctx

def empty : Context := []

instance instEmptyCollection : EmptyCollection Context where
  emptyCollection := empty

#check (∅ : Context)

-- instance instMembership : Membership (String × Ty) Context where
  -- mem ctx p := List.instMembership.mem ctx ⟨p.1, .inl p.2⟩

-- Because of outParam, this doesn't work
-- instance instMembership2 : Membership (String × So) Context where
  -- mem ctx p := List.instMembership.mem ctx ⟨p.1, .inr p.2⟩

notation:52 x " type" => (x, Sum.inr So.type)
notation:52 x " ∷ " T:53 => (x, Sum.inl T)

abbrev append (ctx1 ctx2 : Context) := List.append ctx2 ctx1

def IsBoundVar (ctx : Context) (v : String) := match ctx with
| [] => false
| head :: tail =>
  if head.2.isLeft ∧ head.1 = v then
    true
  else
    IsBoundVar tail v

def IsBoundTvar (ctx : Context) (v : String) := match ctx with
| [] => false
| head :: tail =>
  if head.2.isRight ∧ head.1 = v then
    true
  else
    IsBoundTvar tail v

@[simp]
lemma IsBoundTvar.cons : ()

#check Lean.MetavarContext.isWellFormed

/-- A type is bound by a context if all its free type variables are bound -/
def _root_.Ty.IsBoundBy (T : Ty) (ctx : Context) := ∀ X, T.Free X → IsBoundTvar ctx X

inductive IsWellFormed : Context → Prop where
  | empty : IsWellFormed ∅
  /-- A context stays well formed if we push a variable with a type which is bound by the context -/
  | push_ty : ∀ ctx x T,
      T.IsBoundBy ctx →
      IsWellFormed ctx →
      IsWellFormed (ctx.push_var x T)
  /--
  A context stays well formed if we push a fresh (unbound) type variable.

  This requirement matches the no-shadowing requirement in HasType.tabs.
  -/
  | push_tvar : ∀ ctx X so,
      ¬ ctx.IsBoundTvar X →
      IsWellFormed ctx →
      IsWellFormed (ctx.push_tvar X so)


example : IsWellFormed ["X" type, "Y" type] := by
  apply IsWellFormed.push_tvar
  · simp
  apply IsWellFormed.push_tvar

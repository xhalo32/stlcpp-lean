import Mathlib.Tactic
import STLC.Ty

inductive Term where
  -- STLC core
  | Var (name : String)
  | Abs (name : String) (T : Ty) (body : Term)
  | App (t₁ t₂ : Term)

   -- Unit
  | Trivial

  -- Boolean
  | True
  | False
  | Ite (cond if_true if_false : Term)
  | Eq (left right : Term)

  -- Integer
  | Int (n : ℤ)

  -- List
  | Nil (T : Ty)
  | Cons (head tail : Term)
  | LCase (t : Term)
      (nil_t : Term)
      (head_var : String) (tail_var : String) (cons_t : Term)

  -- Prod
  | Pair (left right : Term)
  | Fst (t : Term)
  | Snd (t : Term)

  -- Sum
  | Inl (t : Term) (T₂ : Ty)
  | Inr (t : Term) (T₁ : Ty)
  | Case (t : Term)
      (inl_var : String) (inl_t : Term)
      (inr_var : String) (inr_t : Term)

  -- Sugar
  | Let (name : String) (value_expr body : Term)

  -- Recursion
  | Fix (t : Term)
deriving Repr

/- Omitted other definitions about Context, Value, subst etc. -/

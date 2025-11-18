import SecondOrder.DeBruijn.Parser

namespace Term

/--
Map over all free variables
-/
def mapFree (f : ℕ → ℕ) (t : Term) := aux f t 0
where aux (k) (t) (d : Nat) := match t with
| var name => if name >= d then var (f name) else t
| abs T body => abs T <| aux k body (d + 1)
| app t₁ t₂ => app (aux k t₁ d) (aux k t₂ d)
| tabs body => tabs <| aux k body (d + 1)
| tapp t₁ T => tapp (aux k t₁ (d + 1)) T

def shift (k : Nat) := mapFree (· + k)

def subst (i : Nat) (s : Term) (t : Term) :=
  match t with
  | var j => if i = j then s else t
  | abs T t₁ => abs T (subst (i + 1) (shift 1 s) t₁)
  | app t₁ t₂ => app (subst i s t₁) (subst i s t₂)
  | tapp t₁ T => tapp (subst i s t₁) T
  | tabs t₁ => tabs (subst i s t₁)

def subst_ty (I : Nat) (S : Ty) (t : Term) :=
  match t with
  | var _ => t
  | abs T t₁ => abs (Ty.subst I S T) (subst_ty I S t₁)
  | app t₁ t₂ => app (subst_ty I S t₁) (subst_ty I S t₂)
  | tapp t₁ T => tapp (subst_ty I S t₁) T
  | tabs t₁ => tabs (subst_ty (I + 1) (Ty.shift 1 S) t₁)
  -- | pi T₁ => pi (subst (I + 1) (shift 1 S) T₁)

/-- A free occurrence of a term variable name -/
def HasFree (t : Term) (i : Nat) : Prop := match t with
  | var j => j = i
  | app t₁ t₂ => t₁.HasFree i ∨ t₂.HasFree i
  | abs _T t₁ => t₁.HasFree (i + 1)
  | tabs t₁ => t₁.HasFree i
  | tapp t₁ _T => t₁.HasFree i

scoped notation:60 "[" x " ↦ " s "]" t:61 => subst x s t
scoped notation:60 "[" X " ↦' " S "]" t:61 => subst_ty X S t

#eval [0 ↦ ⟪fun T, fun x : T, x⟫](var 0)

theorem subst_not_hasFree_zero : ¬ HasFree ([0 ↦ s]t) 0 := by
  sorry

/--
Unshifts a term. To avoid capture, the term should not contain a free occurrence of 0.
-/
def unshift := mapFree Nat.pred

#eval unshift (abs (.tvar 0) (var 1))

theorem unshift_shift_one : Function.LeftInverse unshift (shift 1) := by
  sorry

theorem shift_unshift_of_not_hasFree_zero (h : ¬ HasFree t 0) : (shift 1) (unshift t) = t := by
  sorry

end Term

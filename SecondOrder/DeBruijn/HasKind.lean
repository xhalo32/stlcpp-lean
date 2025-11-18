import SecondOrder.DeBruijn.Context

inductive Kind where
| type
deriving Repr, DecidableEq

open scoped Context2 in
/--
Kinding relation.
The only kind in second-order calculus is `*` or `Type`.
-/
inductive HasKind : Context2 → Ty → Kind → Prop where
| tvar : ∀ Δ name, name < Δ → HasKind Δ (.tvar name) .type
| arrow : ∀ Δ T₁ T₂,
  HasKind Δ T₁ .type →
  HasKind Δ T₂ .type →
  HasKind Δ (.arrow T₁ T₂) .type
| pi : ∀ Δ T₁ K,
  HasKind (⇑Δ) T₁ K →
  HasKind Δ (.pi T₁) K

namespace HasKind

notation:50 Δ:51 " ⊢ " T:53 " ∷ " K => HasKind Δ T K

example : 0 ⊢ .pi (.tvar 0) ∷ .type := by
  apply pi
  apply tvar
  simp

-- An unbound type variable is not properly formed.
example : ¬ 0 ⊢ .tvar 0 ∷ .type := by
  intro hf
  cases hf
  contradiction

end HasKind

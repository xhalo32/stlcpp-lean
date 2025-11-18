import SecondOrder.DeBruijn.Ty

/-!
# Context

We define context in the polymorphic lambda calculus as a pair of (type variable context, term variable context).
Type variable contexts are often denoted using `Δ` and term variable contexts use `Γ` as usual.

## Indices

A type variable context is represented simply as a natural number:
- 0 denotes that the context is empty
- `n` denotes that the context binds all type variables less than `n`.

A term variable context is represented by a stack of types.
The topmost type in the stack is the type of the variable 0.

## Resources

- https://plfa.github.io/DeBruijn/
- https://min-nguyen.github.io/tex/lambda-calculus/lambda-calculus.pdf
-/

/--
Type variable context
-/
abbrev Context2 := Nat

namespace Context2

variable (Δ : Context2)

-- abbrev shift (k : Nat) (Δ : Context2) := Δ + k

scoped notation:99 "⇑" Δ => Δ + 1

end Context2

abbrev Context := List Ty

namespace Context


-- def shift2 (k : Nat) (Γ : Context) := Ty.shift k <$> Γ

-- def shift (k : Nat) (Γ : Context) := Ty.shift k <$> Γ

scoped notation:99 "⇑'" Γ => Ty.shift 1 <$> Γ

abbrev push (Γ : Context) (T : Ty) := T :: Γ

-- def get (Γ : Context) (n : Nat) : Option Ty := match Γ, n with
-- | T :: _, 0 => some T
-- | _ :: Γ', n + 1 => Context.get Γ' n
-- | _, _ => none

instance : Membership (Nat × Ty) Context where
  mem Γ := fun ⟨i, T⟩ ↦ Γ[i]? = some T

@[simp]
theorem mem_def {Γ : Context} : ⟨i, T⟩ ∈ Γ ↔ Γ[i]? = some T := Iff.rfl

-- @[simp]
-- theorem get_nil : get [] i = none := rfl

-- @[simp]
-- theorem get_cons_zero {Γ : Context} : get (T :: Γ) 0 = some T := rfl

-- @[simp]
-- theorem get_cons_succ {Γ : Context} : get (T :: Γ) (i + 1) = get Γ i := rfl

notation:52 x " ∷ " T:53 => ((x : Nat), (T : Ty))

example : (0, .tvar 0) ∈ ([.tvar 0] : Context) := by
  simp

end Context

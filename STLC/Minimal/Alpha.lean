import STLC.Minimal.Term

namespace Term

def FVctx (t : Term) (ctx : Finset String) : Finset String := match t with
  | .var name => if name ∈ ctx then ∅ else {name}
  | .abs name T body => FVctx body (insert name ctx)
  | .app t₁ t₂ => FVctx t₁ ctx ∪ FVctx t₂ ctx
  | .tapp t₁ T => FVctx t₁ ctx
  | .tabs name so body => FVctx body ctx

def FV (t : Term) := FVctx t ∅

#eval FV (abs "x" (.tvar "X") (var "x"))
#eval FV (abs "x" (.tvar "X") (var "y"))

-- def IsFree (t : Term) (x : String) := match t with
--   | .var name => name = x
--   | .abs name T body => if name = x then False else IsFree body x
--   | .app t₁ t₂ => IsFree t₁ x ∨ IsFree t₂ x
--   | .tapp t₁ T => IsFree t₁ x
--   | .tabs name so body => IsFree body x

-- theorem FV.mem_iff_isFree : x ∈ FV t ↔ HasFree t x := by
  -- sorry

def HasBinding (t : Term) (x : String) := match t with
  | .var name => False
  | .abs name T body => if name = x then True else HasBinding body x
  | .app t₁ t₂ => HasBinding t₁ x ∨ HasBinding t₂ x
  | .tapp t₁ T => HasBinding t₁ x
  | .tabs name so body => HasBinding body x


/-- Renaming x to y in t₁ yields t₂ -/
inductive Rename (x y : String) : Term → Term → Prop where
  | abs :
    -- y must not be a free nor a binding variable
    y ∉ FV t₁ →
    ¬ HasBinding t₁ y →
    Rename x y (abs x T t₁) (abs y T ([x ↦ var y]t₁))

inductive AlphaEquiv : Term → Term → Prop where
  | rename : Rename x y t₁ t₂ → AlphaEquiv t₁ t₂
  -- compatibility
  | app1 : AlphaEquiv t₁ t₂ → AlphaEquiv (app t₁ s) (app t₂ s)
  | app2 : AlphaEquiv t₁ t₂ → AlphaEquiv (app s t₁) (app s t₂)
  | abs1 : AlphaEquiv t₁ t₂ → AlphaEquiv (abs z T t₁) (abs z T t₂)

  -- equivalence relation
  | refl : AlphaEquiv t t
  | symm : AlphaEquiv t s → AlphaEquiv s t
  | trans : AlphaEquiv t₁ t₂ → AlphaEquiv t₂ t₃ → AlphaEquiv t₁ t₃

-- TODO alpha equivalence is decidable

end Term

-- A type T has an alpha equivalence if its elements are alpha-equivalent when
-- they are equal modulo binder renaming
class HasAlphaEquiv (T : Type) where
  AlphaEquiv (t₁ : T) (t₂ : T) : Prop

notation t₁ " ≈α " t₂ => HasAlphaEquiv.AlphaEquiv t₁ t₂

instance : HasAlphaEquiv Term where
  AlphaEquiv := Term.AlphaEquiv

namespace Term.AlphaEquiv

example {T} : (app (abs "x" T (app (var "x") (abs "z" T (app (var "x") (var "y"))))) (var "z"))
  ≈α (app (abs "u" T (app (var "u") (abs "z" T (app (var "u") (var "y"))))) (var "z")) := by
  apply app1
  apply rename
  apply Rename.abs
  · simp [FV, FVctx]
  · simp [HasBinding]

example {T} : (app (abs "x" T (app (var "x") (abs "z" T (app (var "x") (var "y"))))) (var "z"))
  ≈α (app (abs "z" T (app (var "z") (abs "x" T (app (var "z") (var "y"))))) (var "z")) := by
  apply app1

  -- rename x to z'
  apply trans (t₂ := abs "z'" T (app (var "z'") (abs "z" T (app (var "z'") (var "y")))))
  · apply rename
    apply Rename.abs
    · simp [FV, FVctx]
    · simp [HasBinding]

  -- rename z to x
  apply trans (t₂ := abs "z'" T (app (var "z'") (abs "x" T (app (var "z'") (var "y")))))
  · apply abs1
    apply app2
    apply rename
    apply Rename.abs
    · simp [FV, FVctx]
    · simp [HasBinding]

  -- rename z' back to z
  apply rename
  apply Rename.abs
  · simp [FV, FVctx]
  · simp [HasBinding]


example {T} : ¬ (app (abs "x" T (app (var "x") (abs "z" T (app (var "x") (var "y"))))) (var "z"))
  ≈α (app (abs "y" T (app (var "y") (abs "z" T (app (var "y") (var "y"))))) (var "z")) := by
  intro h
  -- y is free so it must not be the target name
  admit

-- #eval ["x" ↦ var "z"] abs "z'" (.tvar "X") (app (var "z'") (abs "x" (.tvar "X") (app (var "z'") (var "y"))))

-- class HasBinders (T : Type) where
--   binder : Prop


end Term.AlphaEquiv


namespace Ty

/-- Renaming x to y in t₁ yields t₂ -/
inductive Rename (x y : String) : Ty → Ty → Prop where
  | abs :
    -- y must not be a free nor a binding variable
    y ∉ FV t₁ →
    ¬ IsBinding t₁ y →
    Rename x y (abs x T t₁) (abs y T ([x ↦ var y]t₁))

inductive AlphaEquiv : Ty → Ty → Prop where
  | rename : Rename x y t₁ t₂ → AlphaEquiv t₁ t₂
  -- compatibility
  | app1 : AlphaEquiv t₁ t₂ → AlphaEquiv (app t₁ s) (app t₂ s)
  | app2 : AlphaEquiv t₁ t₂ → AlphaEquiv (app s t₁) (app s t₂)
  | abs1 : AlphaEquiv t₁ t₂ → AlphaEquiv (abs z T t₁) (abs z T t₂)

  -- equivalence relation
  | refl : AlphaEquiv T T
  | symm : AlphaEquiv T s → AlphaEquiv s T
  | trans : AlphaEquiv t₁ t₂ → AlphaEquiv t₂ t₃ → AlphaEquiv t₁ t₃

-- TODO prove that De Bruijn terms are alpha equivalence classes

end Ty

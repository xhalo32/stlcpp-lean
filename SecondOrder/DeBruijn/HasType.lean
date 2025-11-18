import SecondOrder.DeBruijn.Term
import SecondOrder.DeBruijn.HasKind
import SecondOrder.DeBruijn.Context
import Lean

open scoped Context2 Context in
/--
# Hypothetical Typing Judgment

Typing always happens with both a type context (`Context2`) and term context (`Context`).

See page 79 https://www.cse.chalmers.se/research/group/logic/TypesSS05/Extra/lectnotes_vol1.pdf
or https://min-nguyen.github.io/tex/lambda-calculus/lambda-calculus.pdf (typing rules are incorrect)
-/
inductive HasType : Context2 → Context → Term → Ty → Prop where
  -- STLC core
  | var (x) :
    (h : (x, T) ∈ Γ) →
    ---------------------
    HasType Δ Γ (.var x) T

  | abst (t₁ T₁ T₂) :
    -- Pushing to context implicitly requires the type to be properly formed, see 3.4.4
    (h1 : HasKind Δ T₁ .type) →
    (h2 : HasType Δ (Γ.push T₁) t₁ T₂) →
    -------------------------------------
    HasType Δ Γ (.abs T₁ t₁) (.arrow T₁ T₂)

  | appl (t₁ t₂ T T₂) :
    (h1 : HasType Δ Γ t₁ (.arrow T₂ T)) →
    (h2 : HasType Δ Γ t₂ T₂) →
    --------------------------
    HasType Δ Γ (.app t₁ t₂) T

  -- System F core
  | abst2 (t₁ T₂) :
    (h : HasType (⇑Δ) (⇑'Γ) t₁ T₂) →
    ------------------------------
    HasType Δ Γ (.tabs t₁) (.pi T₂)

  | appl2 (t₁ T₁ T₁' T₂) :
    (h1 : HasKind Δ T₂ .type) →
    (h2 : Ty.Subst 0 T₂ T₁ T₁') →
    (h3 : HasType Δ Γ t₁ (.pi T₁)) →
    ----------------------------
    HasType Δ Γ (.tapp t₁ T₂) T₁'

namespace HasType

-- Because there are two contexts, we make a macro to process them as a pair
syntax:50 term " ⊢ " term " : " term : term

macro_rules
  | `(($Δ:term, $Γ:term) ⊢ $t:term : $T:term) => `(HasType $Δ $Γ $t $T)

@[app_unexpander HasType]
def unexpandLet : Lean.PrettyPrinter.Unexpander
  | `($_hasType $Δ:term $Γ:term $t:term $T:term) =>
    `(($Δ, $Γ) ⊢ $t : $T)
  | _ => throw ()

#check (1, 2)

variable {t T T₁ T₂ Δ Γ}

#check HasType Δ Γ t T

lemma canonical_abs (h : (Δ, []) ⊢ t : .arrow T₁ T₂) (ht : t.Value) :
    ∃ t₁, t = .abs T₁ t₁ := by
  cases ht with
  | inl ht =>
    obtain ⟨T, t₁, rfl⟩ := ht
    cases h
    simp
  | inr ht =>
    obtain ⟨t₁, rfl⟩ := ht
    nomatch h

lemma canonical_tabs (h : (Δ, []) ⊢ t : .pi T₁) (ht : t.Value) :
    ∃ t₁, t = .tabs t₁ := by
  cases ht with
  | inl ht =>
    obtain ⟨T, t₁, rfl⟩ := ht
    nomatch h
  | inr ht =>
    obtain ⟨t₁, rfl⟩ := ht
    cases h
    simp

end HasType

theorem HasType.maxFree_zero (h : (0, Γ) ⊢ t : T) : T.maxFree = 0 := by
  sorry

section computational

open scoped Context2 in
def has_kind (Δ : Context2) (T : Ty) : Option Kind := match T with
| .tvar name => if name < Δ then some .type else none
| .arrow dom cod => match has_kind Δ dom, has_kind Δ cod with
  | .some .type, .some .type => .some .type
  | _, _ => .none
| .pi T => has_kind (⇑Δ) T

open scoped Context2 Context in
def has_type (Δ : Context2) (Γ : Context) (t : Term) : Option Ty := match t with
| .var name => Γ[name]?
| .abs T₁ body => do
  let _K ← has_kind Δ T₁
  let T₂ ← has_type Δ (Γ.push T₁) body
  return .arrow T₁ T₂
| .app t₁ t₂ => do
  if let (.arrow T₂ T) ← has_type Δ Γ t₁ then
    if T₂ = (← has_type Δ Γ t₂) then
      some T
    else
      none
  else none
| .tapp t₁ T₂ => do
  if .type = (← has_kind Δ T₂) then
    if let (.pi T₁) ← has_type Δ Γ t₁ then
      Ty.subst 0 T₂ T₁
    else none
  else none
| .tabs body => do
  let T₁ ← has_type (⇑Δ) (⇑'Γ) body
  return .pi T₁
termination_by sizeOf t

#eval has_type 0 [] (.tabs (.abs (.tvar 0) (.var 0)))
#eval has_type 0 [] (.tabs (.abs (.tvar 0) (.var 1)))
#eval has_type 0 [] (.tabs (.abs (.tvar 1) (.var 0)))
#eval has_type 1 [] (.tabs (.abs (.tvar 1) (.var 0)))

theorem has_type_spec_none (h : has_type Δ Γ t = none) : ¬ HasType Δ Γ t T := by
  sorry

theorem has_type_spec_some (h : has_type Δ Γ t = some T) : HasType Δ Γ t T := by
  sorry

end computational

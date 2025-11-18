import SecondOrder.DeBruijn.Term
import SecondOrder.DeBruijn.Ty

open Std Internal Parsec String

-- import Std.Lean.Data.Parsec

/-!
Parsers for De Bruijn indexed terms and types.
-/

def isWs (c : Char) : Bool := c = '\u0009' ∨ c = '\u000a' ∨ c = '\u000d' ∨ c = '\u0020'

@[inline]
def ws1 : Parser Unit := do
  _ ← many1 <| satisfy isWs

def keywords := ["pi", "fun"]

namespace Ty

@[inline]
def parse_name : Parser String := do
  let c1 ← satisfy (Char.isUpper)
  let cs ← manyChars asciiLetter
  let name := s!"{c1}{cs}"
  if name ∈ keywords then
    fail "cannot use keyword as a name"
  else
    pure name

-- This is a bad practice, instead, add attempt in the subparsers around the first "block" which identifies it
notation p1:20 " </> " p2:20 => attempt p1 <|> p2

-- #eval parse_name.run "Abc"

-- #check ws <|> ws </> ws <|> ws

mutual

@[inline]
partial
def parse_tvar (ctx : List String) := do
  let name ← parse_name
  match ctx.idxOf? name with
  | none =>
    fail s!"free type variable: {name}"
  | some i =>
    return tvar i

@[inline]
partial
def parse_arrow (ctx : List String) : Parser Ty := do
  let T1 ← attempt (parser_primary ctx <* ws <* pstring "->") <* ws
  let T2 ← parser ctx
  return arrow T1 T2

@[inline]
partial
def parse_pi (ctx : List String) := do
  -- TODO how to add a cut, i.e. if we see pi and fail, it should not continue to other branches
  let name ← attempt (pstring "pi") *> ws1 *> parse_name <* ws <* pchar ',' <* ws
  let body ← parser (name :: ctx)
  return pi body

@[inline]
partial
def parse_parens (ctx : List String) :=
  attempt (pchar '(') *> ws *> parser ctx <* ws <* pchar ')'

@[inline]
partial
def parser_primary (ctx : List String) := do
  parse_parens ctx <|>
  parse_tvar ctx

@[inline]
partial
def parser (ctx : List String) :=
  parse_pi ctx <|>
  parse_arrow ctx <|>
  parser_primary ctx

end

def parser' := parser [] <* eof

#eval (parser ["A"]).run "A"
#eval (parser ["A"]).run "A -> A"
#eval parser'.run "pi A, A -> A"
#eval parser'.run "pi A, (pi B, B) -> pi B, A"
-- TODO the following have useless error messages because they Parsec doesn't support cuts
#eval parser'.run "pi, abcd"
#eval parser'.run "pi A, B"
#eval parser'.run "pi A, A -> B"

end Ty

namespace Term

def parse_name : Parser String := do
  let c1 ← attempt (satisfy (Char.isLower))
  let cs ← manyChars asciiLetter
  let name := s!"{c1}{cs}"
  if name ∈ keywords then
    fail "cannot use keyword as a name"
  else
    pure name

#eval parse_name.run "abc def"

-- #check Array.push_
-- #loogle (Array ?α) → ?α → Array ?α

mutual

@[inline]
partial
def parse_var (ctx : List String) := do
  let name ← parse_name
  match ctx.idxOf? name with
  | none =>
    fail s!"free variable: {name}"
  | some i =>
    return var i

@[inline]
partial
def parse_app (ctx2 ctx : List String) := do
  let (t1, t2) ← attempt (do
    let t1 ← parser_primary ctx2 ctx <* ws
    let t2 ← parser_primary ctx2 ctx <* ws
    return (t1, t2)
  )
  let ts ← many (parser_primary ctx2 ctx <* ws)
  return ts.foldl app (app t1 t2)

@[inline]
partial
def parse_abs (ctx2 ctx : List String) : Parser Term := do
  let name ← attempt (pstring "fun" *> ws1 *> parse_name) <* ws1 <* pchar ':' <* ws1
  let ty ← Ty.parser ctx2 <* ws <* pchar ',' <* ws
  let body ← parser ctx2 (name :: ctx)
  return abs ty body

@[inline]
partial
def parse_tapp (ctx2 ctx : List String) := do
  -- let (t1, t2) ← (do
  --   let t1 ← parser_primary ctx2 ctx <* ws
  --   let t2 ← Ty.parser_primary ctx2 <* ws
  --   return (t1, t2)
  -- )
  -- let ts ← many (Ty.parser_primary ctx2 <* ws)
  -- return ts.foldl tapp (tapp t1 t2)

  let t1 ← parser_primary ctx2 ctx <* ws
  let ts ← many (Ty.parser_primary ctx2 <* ws)
  return ts.foldl tapp t1

@[inline]
partial
def parse_tabs (ctx2 ctx : List String) := do
  let name ← attempt (pstring "fun" *> ws1 *> Ty.parse_name) <* ws <* pchar ',' <* ws
  let body ← parser (name :: ctx2) ctx
  return tabs body

@[inline]
partial
def parse_parens (ctx2 ctx : List String) :=
  attempt (pchar '(') *> ws *> parser ctx2 ctx <* ws <* pchar ')'

@[inline]
partial
def parser_primary (ctx2 ctx : List String) := do
  parse_parens ctx2 ctx <|>
  parse_var ctx

@[inline]
partial
def fail_type (ctx2 : List String) : Parser Term := fun input => match Ty.parser ctx2 input with
  | .success pos T => .error pos (.other s!"expected term, found type: {repr T}")
  | .error pos msg => .error pos msg

@[inline]
partial
def parser (ctx2 ctx : List String) :=
  parse_abs ctx2 ctx <|>
  parse_tabs ctx2 ctx <|>
  parse_app ctx2 ctx <|>
  parse_tapp ctx2 ctx <|>
  fail_type ctx2 -- helpful message if user supplied a type where a term was expected

end

def parser' : Parser Term := parser [] [] <* eof

#eval (parser [] ["x"]).run "x"
#eval (parser [] ["x"]).run "y"
#eval (parser [] ["x"]).run "fun x : A, x"
#eval parser'.run "fun x : (pi A, A), fun y : (pi B, B), x y"
#eval parser'.run "fun T, fun x : T, x"
#eval parser'.run "fun T, fun x : T, fun S, x"
#eval parser'.run "(fun T, fun x : T, fun S, x) (pi T, T)"
#eval parser'.run "(fun T, fun x : T, fun S, x) T"
#eval parser'.run "fun S, (fun T, fun x : T, fun S, x) S"
#eval parser'.run "fun S, x"
#eval parser'.run "fun S, S"


end Term


section custom_syntax

declare_syntax_cat stlcpp

syntax "⟪" stlcpp "⟫" : term
-- syntax "fun" ident ", " term : stlcpp
syntax "fun" ident ", " stlcpp : stlcpp
syntax "pi" ident ", " stlcpp : stlcpp
syntax "fun" ident ":" stlcpp ", " stlcpp : stlcpp
syntax "(" stlcpp ")" : stlcpp
syntax stlcpp stlcpp : stlcpp
syntax ident : stlcpp

open Lean in
def Ty.toSyntax (T : Ty) : MacroM (TSyntax `term) := match T with
  | .tvar name => do
    let name := Syntax.mkNatLit name
    `(Ty.tvar $name)
  | .arrow dom cod => do
    let d ← Ty.toSyntax dom
    let c ← Ty.toSyntax cod
    `(Ty.arrow $d $c)
  | .pi T => do
    let t ← Ty.toSyntax T
    `(Ty.pi $t)

open Lean in
partial def Term.toSyntax (t : _root_.Term) : MacroM (TSyntax `term) := match t with
  | .var n =>
    let nameLit := Syntax.mkNatLit n
    `(Term.var $nameLit)
  | .app t1 t2 => do
    let s1 ← Term.toSyntax t1
    let s2 ← Term.toSyntax t2
    `(Term.app $s1 $s2)
  | .abs ty bd => do
    let tyStx ← Ty.toSyntax ty
    let bdStx ← Term.toSyntax bd
    `(Term.abs $tyStx $bdStx)
  | .tabs body => do
    let bodyStx ← Term.toSyntax body
    `(Term.tabs $bodyStx)
  | .tapp t ty => do
    let tStx ← Term.toSyntax t
    let tyStx ← Ty.toSyntax ty
    `(Term.tapp $tStx $tyStx)

partial def reprintStlcpp : Lean.Syntax → String
  | stx =>
    match stx with
    -- This is impossible unless terms also carry the name of the variable as metadata
    -- | `(stlcpp| fun $x:ident, $body:term) =>
        -- "fun " ++ x.getId.toString ++ ", " ++ reprintStlcpp body
    | `(stlcpp| fun $x:ident, $body:stlcpp) =>
        "fun " ++ x.getId.toString ++ ", " ++ reprintStlcpp body
    | `(stlcpp| pi $x:ident, $body:stlcpp) =>
        "pi " ++ x.getId.toString ++ ", " ++ reprintStlcpp body
    | `(stlcpp| fun $x:ident : $ty:stlcpp, $body:stlcpp) =>
        "fun " ++ x.getId.toString ++ " : " ++ reprintStlcpp ty ++ ", " ++ reprintStlcpp body
    | `(stlcpp| ($e:stlcpp)) =>
        "(" ++ reprintStlcpp e ++ ")"
    | `(stlcpp| $f:stlcpp $a:stlcpp) =>
        reprintStlcpp f ++ " " ++ reprintStlcpp a
    | `(stlcpp| $x:ident) =>
        x.getId.toString
    | _ =>
        panic! s!"BUG syntax not matched: {stx}" -- should never happen match is exhaustive

macro_rules
  | `(⟪ $t:stlcpp ⟫) =>
      let reprint := reprintStlcpp t
      let e := Term.parser'.run reprint
      match e with
      | .ok t => t.toSyntax
      | .error e => Lean.Macro.throwError e


#eval ⟪ fun T, fun x : T, x ⟫
#eval ⟪ fun T, fun x : (pi S, T), x ⟫
-- These should fail
-- #eval ⟪ fun x : T, x ⟫
-- #eval ⟪ pi S, S ⟫

-- example (t : Term) : ⟪ fun T, fun x : T, t ⟫ = ⟪ fun S, fun x : S, t ⟫ := by
  -- sorry

end custom_syntax

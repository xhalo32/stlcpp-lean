inductive Ty where
  | Unit
  | Boolean
  | Integer
  | List (elem : Ty)

  -- dom → cod
  | Arrow (dom cod : Ty)

  -- left × right
  | Prod (left right : Ty)

  -- left + right
  | Sum (left right : Ty)
deriving Repr, DecidableEq

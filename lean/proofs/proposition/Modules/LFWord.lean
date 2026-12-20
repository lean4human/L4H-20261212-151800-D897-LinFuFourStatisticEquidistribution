namespace LinFu

inductive Letter where
  | T
  | M
  | D
  deriving DecidableEq, Repr

abbrev Word := List Letter

end LinFu

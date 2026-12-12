prelude

namespace MG.F1

inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a

inductive True : Prop where
  | intro : True

inductive False : Prop where

inductive And (a b : Prop) : Prop where
  | intro (left : a) (right : b) : And a b

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

def Not (a : Prop) : Prop := a → False

inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

end MG.F1

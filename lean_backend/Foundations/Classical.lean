prelude
import Foundations.F1

namespace MG.Axiom

axiom propext {a b : Prop} : (a → b) → (b → a) → MG.F1.Eq a b

axiom funext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} :
  (∀ x : α, MG.F1.Eq (f x) (g x)) → MG.F1.Eq f g

axiom em (p : Prop) : MG.F1.Or p (MG.F1.Not p)

inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α

axiom choice {α : Sort u} : Nonempty α → α

end MG.Axiom

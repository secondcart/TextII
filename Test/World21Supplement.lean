import Game.Topics.CantorTheorem

open Set

universe cantorU

/-! 第21回：通常のLeanでの直接証明と別解。 -/

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  let D : Set α := {a | a ∉ f a}
  rcases hf D with ⟨d, hd⟩
  have hi : d ∈ D ↔ d ∉ f d := by rfl
  rw [hd] at hi
  have hn : d ∉ D := by
    intro hm
    exact (hi.mp hm) hm
  exact hn (hi.mpr hn)

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  exact Function.cantor_surjective f

example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  have heq := TextII.sizeLEAntisymm (TextII.cantorSizeLE α) h
  exact TextII.cantorNoEquiv α heq

#print axioms TextII.cantorNotIffNot
#print axioms TextII.cantorNoSurj
#print axioms TextII.cantorStrict
#print axioms TextII.cantorNoReverseInj

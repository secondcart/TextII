import Game.Topics.ChoiceAxiom
import Mathlib.RingTheory.Ideal.Maximal

/-! 講座の補助教材。通常の Lean での帰納法と公理依存性を比較する。 -/
namespace TextII.World24Supplement
set_option autoImplicit false
open Set

theorem finiteChoiceInduction {α : Type*} (n : ℕ) :
    ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) →
      ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  induction n with
  | zero => exact TextII.finiteChoiceZero
  | succ n ih => exact TextII.finiteChoiceStep n ih

-- Mathlib のイデアルを使って極大イデアルの存在を示す別解。
example (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal R, I.IsMaximal := by
  exact Ideal.exists_maximal R

#print axioms TextII.finiteChoice
#print axioms TextII.chooseFromValid
#print axioms TextII.leastChoiceValid
#print axioms TextII.maximalProperIdeal
#print axioms finiteChoiceInduction

end TextII.World24Supplement

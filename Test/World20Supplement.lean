import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

/-! 第20回の補充教材：通常のLeanでの帰納法と係数の変更。 -/

example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  induction n with
  | zero => exact TextII.headEq
  | succ n ih => exact TextII.digitEqStep n ih

example : Function.Injective (fun s : TextII.BitSeq => (1 / 2 : ℝ) * TextII.ternary s) := by
  intro a b h
  change (1 / 2 : ℝ) * TextII.ternary a = (1 / 2 : ℝ) * TextII.ternary b at h
  apply TextII.ternaryInj
  linarith

#print axioms TextII.bitSeqNotCountable
#print axioms TextII.ternaryInj
#print axioms TextII.realsNotCountable
#print axioms TextII.exercise20_4

import Game.Topics.CountableSets

open Set

#eval TextII.intRank 0
#eval TextII.intRank 1
#eval TextII.intRank (-1)
#eval TextII.diagCode (1, 2)

-- 通常のLeanではネストした帰納法も使えます。
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact TextII.triTwiceStep n ih

-- 教科書の数学的な選択原理の議論と、Leanの公理依存性を区別する。
#print axioms TextII.firstIndexInj
#print axioms TextII.countableUnion
#print axioms TextII.commonEnumerationSurj

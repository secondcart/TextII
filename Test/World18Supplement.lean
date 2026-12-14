import Game.Topics.CardinalityBijections

open Set

-- 通常の Lean では帰納法を直接記述できます。
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  induction n with
  | zero => exact TextII.succStageZero
  | succ n ih => exact TextII.succStageStep n ih

-- 教科書の ZF 証明は選択公理不要ですが、この実装は Classical.choose を使います。
#print axioms TextII.schroederBernstein
#print axioms TextII.exercise18_5

-- 整数の符号化を計算する（PosNat の値を作る前の整数の段階）。
#eval TextII.intCode (-3)
#eval TextII.intCode 0
#eval TextII.intCode 3

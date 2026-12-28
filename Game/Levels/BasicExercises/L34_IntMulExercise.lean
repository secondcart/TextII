import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 34
Title "商型上の整数の乗法"

Introduction "
第33問と同じ商型で積を計算します。`(2 − 3)(4 − 1)` を展開すると、正の項と負の項をそれぞれどの成分に集めることになりますか。
"

/-- 商型上の整数の乗法。 -/
Statement : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  Hint "積の代表元を計算し、左辺を一つの類に直します。"
  Hint (hidden := true) "入力例　`change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)`"
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  Hint "第33問と同じく、類の等号を代表元の関係に戻します。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "積の代表元と右辺の代表元の交差和を並べます。"
  Hint (hidden := true) "入力例　`change 11 + 3 = 14 + 0`"
  change 11 + 3 = 14 + 0
  Hint "二つの交差和が等しいことを数値計算で確かめます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.intAddExercise

Conclusion "
### 紙の証明
正の側は `2 × 4 + 3 × 1 = 11`、負の側は `2 × 1 + 3 × 4 = 14` です。組 `(11, 14)` と `(0, 3)` は `11 + 3 = 14 + 0` を満たすので、積は `−3` を表す類です。
"

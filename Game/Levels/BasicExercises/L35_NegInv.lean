import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 35
Title "符号の反転は自身が逆写像"

Introduction "
符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

符号反転が全単射であることを示す準備です。
"

/-- 符号の反転は自身が逆写像。 -/
Statement (n : ℤ) : -(-n) = n := by
  Hint (strict := true) "符号を二回反転すると元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.intMulExercise

Conclusion "
### 紙の証明
n の符号を一度反転すると −n を得る。もう一度反転すると −n の加法逆元になる。−n と n の和は 0 だから、加法逆元の一意性により元の n に戻る。
"

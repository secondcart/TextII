import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 33
Title "商型上の整数の加法"

Introduction "
第26回で作った整数に戻りましょう。`(1, 4)` と `(5, 2)` の表す整数を足したとき、得られる組が `(0, 0)` と違っても、同じ整数になるのはなぜでしょうか。
"

/-- 商型上の整数の加法。 -/
Statement : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  Hint "加法の定義に従って各成分を足し、左辺を一つの組の類に直します。"
  Hint (hidden := true) "入力例　`change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)`"
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  Hint "商の元の等号を `Quotient.sound` で代表元の関係に戻します。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "`TextII.intRel` を交差和の等式で書きます。"
  Hint (hidden := true) "入力例　`change 6 + 0 = 6 + 0`"
  change 6 + 0 = 6 + 0
  Hint "両辺の自然数の和を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.russellImpossible

Conclusion "
### 紙の証明
成分ごとに足して `(6, 6)` を得ます。`(0, 0)` と比べると交差和はともに `6 + 0` です。したがって二つの組は同値で、求める和は零の類です。
"

import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 19
Title "全射性"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

二つの原像の構成を組み合わせます。
"

/-- 全射性。 -/
Statement : Function.Surjective TextII.parityMap := by
  Hint (strict := true) "終域の任意の正の自然数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "偶数かどうかを場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {y}.val % 2 = 0`"
  by_cases h : y.val % 2 = 0
  Hint (strict := true) "偶数の原像を構成した補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.parityEvenPreimage {y} {h}`"
  exact TextII.parityEvenPreimage y h
  Hint (strict := true) "奇数の原像を構成した補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.parityOddPreimage {y} {h}`"
  exact TextII.parityOddPreimage y h

NewTheorem TextII.parityOddPreimage

Conclusion "
### 紙の証明
正の番号 k を取る。偶数なら k/2 と true、奇数なら (k+1)/2 と false を組にする。どちらの商も正の自然数で、対応する式に代入すると元の k が得られる。
"

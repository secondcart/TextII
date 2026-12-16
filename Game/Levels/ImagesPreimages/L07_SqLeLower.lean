import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 7
Title "準備：平方の上界から下側の境界"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

r が非負のとき、平方の上界から x が -r より小さくないことを示します。
"

/-- 準備：平方の上界から下側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  Hint (strict := true) "-{r} ≤ {x} が成り立たないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "不等式の否定から {x} < -{r} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt : {x} < -{r} := lt_of_not_ge {hn}`"
  have hlt : x < -r := lt_of_not_ge hn
  Hint (strict := true) "-{r} より {x} が小さいので差は正です。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 < -{r} - {x} := by linarith`"
  have h1 : 0 < -r - x := by linarith
  Hint (strict := true) "{r} が非負であることと {x} < -{r} を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 < {r} - {x} := by linarith`"
  have h2 : 0 < r - x := by linarith
  Hint (strict := true) "二つの正の因子の積は正です。途中で使う `0 < (-{r} - {x}) * ({r} - {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < (-{r} - {x}) * ({r} - {x}) := mul_pos {h1} {h2}`"
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  Hint (strict := true) "積は x²-r² に等しく、平方の上界と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{h}, {hp}]`"
  nlinarith only [h, hp]

Conclusion "
### 証明を振り返る
x が −r より小さいと、−x は非負の r より大きくなり、x² > r² です。したがって平方の上限から x の下側にも境界が生まれます。
"

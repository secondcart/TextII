import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 8
Title "準備：平方の上界から上側の境界"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

前問と対になる上側の境界の証明です。
"

/-- 準備：平方の上界から上側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  Hint (strict := true) "{x} ≤ {r} が成り立たないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "否定から {r} < {x} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt : {r} < {x} := lt_of_not_ge {hn}`"
  have hlt : r < x := lt_of_not_ge hn
  Hint (strict := true) "{x}-{r} が正であることを示します。途中で使う `0 < {x} - {r}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 < {x} - {r} := by linarith`"
  have h1 : 0 < x - r := by linarith
  Hint (strict := true) "{r} の非負性を使って {x}+{r} が正と示します。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 < {x} + {r} := by linarith`"
  have h2 : 0 < x + r := by linarith
  Hint (strict := true) "正の因子の積は正です。途中で使う `0 < ({x} - {r}) * ({x} + {r})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < ({x} - {r}) * ({x} + {r}) := mul_pos {h1} {h2}`"
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  Hint (strict := true) "x²-r² が正になり、仮定と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{h}, {hp}]`"
  nlinarith only [h, hp]

Conclusion "
### 証明を振り返る
r が非負で x > r なら、平方しても大小が保たれます。これは x² ≤ r² と両立しないため、x ≤ r が必要です。
"

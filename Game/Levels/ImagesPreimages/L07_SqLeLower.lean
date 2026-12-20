import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 7
Title "平方の上界から左端を求める"

Introduction "
平方写像で r² 以下になる入力は、左へどこまで広がるでしょうか。`0 ≤ r` のもとで、もし x が −r より小さければ、平方の差の符号はどうなるか考えます。`by_contra` で背理法を使います。
"

/-- 平方の上界から左端を求める。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  Hint "-{r} ≤ {x} が成り立たないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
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
  Hint (strict := true) "二つの正の差を掛けると、平方の差の符号が分かります。どの定理で積の正値性を得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < (-{r} - {x}) * ({r} - {x}) := mul_pos {h1} {h2}`"
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  Hint "積は x²-r² に等しく、平方の上界と矛盾します。"
  Hint (hidden := true) "入力例　`nlinarith only [{h}, {hp}]`"
  nlinarith only [h, hp]

Conclusion "
### 証明を振り返る
`by_contra` で排中律を使いました。x < −r とすると、−r − x と r − x はともに正です。積を展開すると x² − r² > 0 となり、仮定に矛盾します。よって −r ≤ x です。
"

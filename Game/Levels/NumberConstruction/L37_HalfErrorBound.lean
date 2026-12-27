import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 37
Title "誤差を半分ずつに分ける"

Introduction "
二列の間にもう一列を挟みます。二つの距離がそれぞれ ε/2 未満なら、両端の距離をどう評価できますか。

まず同じ番号の三項を有理数 a、b、c として取り出して考えます。
"

/-- 誤差を半分ずつに分ける。 -/
Statement (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  Hint (strict := true) "`abs_sub_le` で中間の値を経由する三角不等式を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := abs_sub_le {a} {b} {c}`"
  have ht := abs_sub_le a b c
  Hint "二つの距離の上限を足すと ε です。それぞれが厳密に小さいことを使います。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.seqRelSymm abs_sub_le

Conclusion "
### 証明を振り返る
三角不等式から `|a - c| ≤ |a - b| + |b - c|` です。右辺は ε/2 + ε/2 = ε より小さいので、両端の距離も ε 未満です。
"

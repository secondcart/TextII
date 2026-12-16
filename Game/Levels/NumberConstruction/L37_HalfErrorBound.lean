import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 37
Title "誤差を半分ずつに分ける"

Introduction "
Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

途中で `|a - c| ≤ |a - b| + |b - c|` が分かると、どの条件に使えるでしょうか。
"

/-- 誤差を半分ずつに分ける。 -/
Statement (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  Hint (strict := true) "絶対値の三角不等式を用意します。途中で使う `|{a} - {c}| ≤ |{a} - {b}| + |{b} - {c}|` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := abs_sub_le {a} {b} {c}`"
  have ht := abs_sub_le a b c
  Hint (strict := true) "二つの誤差と三角不等式を合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.seqRelSymm abs_sub_le

Conclusion "
### 証明を振り返る
a と c の距離は、b を経由する二つの距離の和以下です。各距離が ε/2 未満なら和は ε 未満なので、両端の距離も ε 未満になります。
"

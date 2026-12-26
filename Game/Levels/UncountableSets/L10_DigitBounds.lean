import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 10
Title "二値列の成分を実数に変える"

Introduction "
二値列を実数に移すとき、別の列が同じ小数を表さないようにするには、どの桁を使えばよいでしょうか。

`TextII.digit` は `false` を実数の 0、`true` を実数の 1 に変えます。三進級数ではこの値を 2 倍してから各位に置くので、三進展開の桁はそれぞれ 0 と 2 です。

ここからは解析学の先取りです。第11〜22問では、等比級数の収束や和の分解などの一般則は、`TextII.geometricConverges` など証明済みの補題として使えます。
"

/-- 二値列の成分を実数に変える。 -/
Statement (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  Hint "`false` と `true` の場合に定義を展開し、数値の不等式を確認します。"
  Hint (hidden := true) "入力例　`cases {b} <;> norm_num [TextII.digit]`"
  cases b <;> norm_num [TextII.digit]

NewDefinition TextII.digit

Conclusion "
### 証明を振り返る
`TextII.digit b` が取り得る値は 0 と 1 だけです。この上下の評価に各位の重みを掛ければ、一つの桁が全体にどれだけ寄与するか分かります。
"

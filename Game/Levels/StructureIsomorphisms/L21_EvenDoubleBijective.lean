import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 21
Title "整数を 2 倍すると偶数全体への全単射になる"

Introduction "
第19・20問から、各偶数に対応する入力の個数についてどこまで言えるでしょうか。
"

/-- 整数を 2 倍すると偶数全体への全単射になる。 -/
Statement : Function.Bijective TextII.evenDouble := by
  Hint "全単射性を二つの条件に分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "同じ偶数に二つの異なる入力が対応しないことは第19問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.evenDoubleInj`"
  exact TextII.evenDoubleInj
  Hint "どの偶数も出力になることは第20問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.evenDoubleSurj`"
  exact TextII.evenDoubleSurj

NewTheorem TextII.evenDoubleSurj

Conclusion "
### 証明を振り返る
各偶数には原像がちょうど一つあります。この全単射から整数全体と偶数全体の濃度が等しいことが分かります。
"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 17
Title "整数の符号を反転する"

Introduction "
第16問の成分交換を `TextII.mkInt (3, 1)` に使うと、どの組で反数を表せますか。

今回は入力が一つなので、商型に操作を移す関数は `Quotient.liftOn` です。
"

/-- 整数の符号を反転する。 -/
Statement : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  Hint "反数の定義で足す分と引く分を交換し、右辺の組と比べます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intNeg Quotient.liftOn
NewTheorem TextII.intNegRespect

Conclusion "
### 紙の証明
(3, 1) の表す数は 2 です。成分を交換した (1, 3) は −2 を表します。第16問により、別の代表元から始めても同じ反数になります。
"

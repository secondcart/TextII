import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 12
Title "重みの級数も収束する"

Introduction "
第 n 桁に 1 を置いたときの寄与を `weight n` と書き、(2/3)(1/3)ⁿ と定めます。添字は 0 からです。
"

/-- 重みの級数も収束する。 -/
Statement : Summable TextII.weight := by
  Hint (strict := true) "前問のすべての項に同じ係数 2/3 が掛かっています。定数倍で収束は保たれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.scaleSeries (2 / 3) TextII.geoSummable`"
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable

NewDefinition TextII.weight
NewTheorem TextII.scaleSeries TextII.geoSummable

Conclusion "
### 紙の証明
重みの部分和は対応する等比級数の部分和の 2/3 倍です。もとの部分和に極限があるので、定数倍した部分和にも極限があります。
"

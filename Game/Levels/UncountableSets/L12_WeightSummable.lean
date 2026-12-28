import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 12
Title "重みの級数も収束する"

Introduction "
第11問の等比級数を、最初の桁が 2 のときの寄与に合わせて調整しましょう。

第 n 成分の重みは `(2 / 3) * (1 / 3) ^ n` です。すべての項に同じ数を掛けると収束はどうなりますか。
"

/-- 重みの級数も収束する。 -/
Statement : Summable TextII.weight := by
  Hint "第11問の `TextII.geoSummable` で扱った等比級数の各項に、同じ係数 2/3 が掛かっています。定数倍で収束は保たれます。"
  Hint (hidden := true) "入力例　`exact TextII.scaleSeries (2 / 3) TextII.geoSummable`"
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable

NewDefinition TextII.weight
NewTheorem TextII.scaleSeries TextII.geoSummable summable_geometric_of_lt_one

Conclusion "
### 紙の証明
初項を 2/3 に変えても、公比は 1/3 のままです。`TextII.scaleSeries` を使うと、収束の証明を定数倍した級数にも利用できます。
"

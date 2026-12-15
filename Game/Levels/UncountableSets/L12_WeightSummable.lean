import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 12
Title "重みの級数も収束する"

Introduction "重みの級数も収束する。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 重みの級数も収束する。 -/
Statement : Summable TextII.weight := by
  Hint "公比1/3の幾何級数の各項に2/3を掛けたものです。"
  exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable

NewDefinition TextII.weight
NewTheorem Summable.mul_left TextII.geoSummable

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 37
Title "演習20.4-A：有理数と無理数の和は全実数"

Introduction "演習20.4-A：有理数と無理数の和は全実数。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 演習20.4-A：有理数と無理数の和は全実数。 -/
Statement : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  Hint "集合の等号を任意の元の所属の同値に帰着します。"
  apply Set.ext
  Hint "任意の実数を取ります。"
  intro x
  Hint "和集合と差集合の所属条件を展開します。"
  change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True
  Hint "排中律により有理数に属するかどうかを場合分けします。"
  by_cases h : x ∈ TextII.rationalReals
  Hint "属する場合は左の選言が真です。"
  simp [h]
  Hint "属さない場合は右の選言が真です。"
  simp [h]

NewDefinition TextII.irrationalReals

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

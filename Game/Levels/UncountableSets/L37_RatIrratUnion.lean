import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 37
Title "有理数と無理数の和は全実数"

Introduction "
実数全体を有理数と無理数に分けます。一方の可算性と全体の非可算性を使うと、もう一方の大きさはどう制約されるでしょうか。

集合の等号を任意の元の所属の同値に帰着します。
"

/-- 有理数と無理数の和は全実数。 -/
Statement : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  Hint (strict := true) "集合の等号を任意の元の所属の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の実数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "和集合と差集合の所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]`"
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  Hint (strict := true) "排中律により有理数に属するかどうかを場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {x} ∈ TextII.rationalReals`"
  by_cases h : x ∈ TextII.rationalReals
  Hint (strict := true) "属する場合は左の選言が真です。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{h}]`"
  simp [h]
  Hint (strict := true) "属さない場合は右の選言が真です。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{h}]`"
  simp [h]

NewDefinition TextII.irrationalReals

Conclusion "
### 紙の証明
実数 x が有理数として表せるかどうかで場合を分ける。表せれば有理数の集合に、表せなければ無理数の集合に入るので、和集合はすべての実数を含む。逆の包含は明らかである。
"

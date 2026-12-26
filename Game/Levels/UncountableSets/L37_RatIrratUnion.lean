import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 37
Title "有理数と無理数の和集合は実数全体"

Introduction "
有理数で表せる点と残りの点を合わせると、実数直線上に漏れはあるでしょうか。

`TextII.irrationalReals` は実数全体から有理数を除いた集合です。ある一点の所属を考えると、どの命題で場合分けすればよいでしょうか。
"

/-- 有理数と無理数の和集合は実数全体。 -/
Statement : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  Hint "集合の外延性で実数を一つ取り、左辺の二つの集合のどちらかに入る条件を調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "和集合と差集合の所属条件を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]`"
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  Hint (strict := true) "排中律により有理数に属するかどうかを場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {x} ∈ TextII.rationalReals`"
  by_cases h : x ∈ TextII.rationalReals
  Hint "属する場合は左の選言が真です。"
  Hint (hidden := true) "入力例　`simp [{h}]`"
  simp [h]
  Hint "属さない場合は右の選言が真です。"
  Hint (hidden := true) "入力例　`simp [{h}]`"
  simp [h]

NewDefinition TextII.irrationalReals

Conclusion "
### 紙の証明
実数 x を一つ取ります。x が有理数なら左の集合に属し、有理数でなければ右の集合に属します。逆にどちらに属しても実数です。したがって和集合は実数全体です。`by_cases` で有理数かどうかに排中律を使いました。
"

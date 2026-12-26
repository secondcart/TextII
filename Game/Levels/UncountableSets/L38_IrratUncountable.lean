import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 38
Title "無理数は非可算"

Introduction "
第36問で実数の一部分は可算だと分かりました。残りの無理数まで可算だったら、どんな矛盾が起きるでしょうか。

第37問の集合の等式を、二つの可算集合の和集合に関する定理と組み合わせます。
"

/-- 無理数は非可算。 -/
Statement : ¬ TextII.irrationalReals.Countable := by
  Hint "無理数全体が可算であると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第36問の結果と仮定を使い、二つの可算集合の和集合も可算だと示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hu := Set.Countable.union TextII.rationalRealsCountable {h}`"
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  Hint "この和集合は実数の全体集合です。"
  Hint (hidden := true) "入力例　`rw [TextII.rationalIrrationalUnion] at {hu}`"
  rw [TextII.rationalIrrationalUnion] at hu
  Hint "全体集合の可算性は型全体の可算性と同値であり、実数の非可算性に矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.realsNotCountable (Set.countable_univ_iff.mp {hu})`"
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

NewTheorem Set.Countable.union TextII.rationalRealsCountable TextII.rationalIrrationalUnion

Conclusion "
### 紙の証明
無理数が可算だとすると、有理数との和集合も可算です。ところがこの和集合は実数全体であり、第31問の非可算性と矛盾します。したがって無理数は非可算です。
"

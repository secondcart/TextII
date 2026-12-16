import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 38
Title "無理数は非可算"

Introduction "
任意演習です。一般の可算和では選択原理が関係しますが、今回は二つの可算集合の和だけを使います。
"

/-- 無理数は非可算。 -/
Statement : ¬ TextII.irrationalReals.Countable := by
  Hint (strict := true) "無理数全体が可算であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "有理数全体も可算なので、二つの可算集合の和も可算です。"
  Hint (hidden := true) (strict := true) "入力例　`have hu := Set.Countable.union TextII.rationalRealsCountable {h}`"
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  Hint (strict := true) "この和集合は実数の全体集合です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.rationalIrrationalUnion] at {hu}`"
  rw [TextII.rationalIrrationalUnion] at hu
  Hint (strict := true) "全体集合の可算性は型全体の可算性と同値であり、実数の非可算性に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.realsNotCountable (Set.countable_univ_iff.mp {hu})`"
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

NewTheorem Set.Countable.union TextII.rationalRealsCountable TextII.rationalIrrationalUnion TextII.exercise20_4

Conclusion "
### 紙の証明
有理数は可算である。無理数も可算だと仮定すれば、この二集合の和も可算になる。和集合は実数全体に一致するので、実数の非可算性と矛盾する。
"

import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 38
Title "演習20.4-B：無理数は非可算"

Introduction "任意演習です。一般の可算和では選択原理が関係しますが、今回は二つの可算集合の和だけを使います。"

/-- 演習20.4-B：無理数は非可算。 -/
Statement : ¬ TextII.irrationalReals.Countable := by
  Hint "無理数全体が可算であると仮定します。"
  intro h
  Hint "有理数全体も可算なので、二つの可算集合の和も可算です。"
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  Hint "この和集合は実数の全体集合です。"
  rw [TextII.rationalIrrationalUnion] at hu
  Hint "全体集合の可算性は型全体の可算性と同値であり、定理20.2に矛盾します。"
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

NewTheorem Set.Countable.union TextII.rationalRealsCountable TextII.rationalIrrationalUnion TextII.exercise20_4

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

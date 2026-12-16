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
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "有理数全体も可算なので、二つの可算集合の和も可算です。"
  Hint (hidden := true) "入力例：`have hu := Set.Countable.union TextII.rationalRealsCountable h`。変数名は画面に合わせてください。"
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  Hint "この和集合は実数の全体集合です。"
  Hint (hidden := true) "入力例：`rw [TextII.rationalIrrationalUnion] at hu`。変数名は画面に合わせてください。"
  rw [TextII.rationalIrrationalUnion] at hu
  Hint "全体集合の可算性は型全体の可算性と同値であり、定理20.2に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)`。変数名は画面に合わせてください。"
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

NewTheorem Set.Countable.union TextII.rationalRealsCountable TextII.rationalIrrationalUnion TextII.exercise20_4

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 無理数全体が可算であると仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 有理数全体も可算なので、二つの可算集合の和も可算です。 Lean：`have hu := Set.Countable.union TextII.rationalRealsCountable h`\n3. 等式または同値を用いて書き換える。 この和集合は実数の全体集合です。 Lean：`rw [TextII.rationalIrrationalUnion] at hu`\n4. 得られた証明を現在の結論に適用する。 全体集合の可算性は型全体の可算性と同値であり、定理20.2に矛盾します。 Lean：`exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)`"

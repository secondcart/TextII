import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 25
Title "二対象の模型　自分の部分集合でも自分の元ではない"

Introduction "
第24問のように出発点と結果が一致する場合、第21問の二つの結論はどんな形になりますか。
"

/-- 二対象の模型　自分の部分集合でも自分の元ではない。 -/
Statement : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  Hint "第21問の関係を `TextII.toyMem`、二つの対象をともに `true` として、第24問の結果を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded`"
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

Conclusion "
### 証明を振り返る
`true` のどの元も当然 `true` に属します。しかし `true` 自身は `true` に属しません。集合で書けば `{∅} ⊆ {∅}` と `{∅} ∉ {∅}` です。
"

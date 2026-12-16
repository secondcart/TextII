import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 26
Title "発展：有理数の加法と第一代表元"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

仮定の交差積を展開します。
"

/-- 発展：有理数の加法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  Hint (strict := true) "仮定の交差積を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint (strict := true) "加法の代表元を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratAddPair]`"
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  Hint (strict := true) "差は仮定の等式の差に分母の平方を掛けたものです。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination ({q}.2.val ^ 2) * {hp}`"
  linear_combination (q.2.val ^ 2) * hp

NewDefinition TextII.ratAddPair
NewTheorem TextII.rawRatNotTrans

Conclusion "
### 証明を振り返る
一つ目の分数を同値な表現に替えた二つの和を通分すると、もとの交差積の等式が使えます。固定した二つ目の分数は両辺に同じ寄与をします。
"

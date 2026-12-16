import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 27
Title "発展：有理数の加法と第二代表元"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

第二代表元の仮定を展開します。
"

/-- 発展：有理数の加法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  Hint (strict := true) "第二代表元の仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint (strict := true) "目標を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratAddPair]`"
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  Hint (strict := true) "第一の分母の平方を掛けた等式です。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination ({p}.2.val ^ 2) * {hq}`"
  linear_combination (p.2.val ^ 2) * hq

NewTheorem TextII.ratAddLeft

Conclusion "
### 証明を振り返る
一つ目を固定し、二つ目の分数だけを同値な組に替えても、和の交差積の等式は保たれます。これで両方の位置の取り替えがそろいました。
"

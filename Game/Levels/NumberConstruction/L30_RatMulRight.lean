import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 30
Title "発展：有理数の乗法と第二代表元"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

式を整理して `p.1 * q.1 * (↑p.2 * ↑q'.2) = ↑p.2 * ↑q.2 * (p.1 * q'.1)` という形で考えてみましょう。
"

/-- 発展：有理数の乗法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  Hint (strict := true) "仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint (strict := true) "目標を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratMulPair]`"
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  Hint (strict := true) "第一の分子と分母を掛けます。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination ({p}.1 * {p}.2.val) * {hq}`"
  linear_combination (p.1 * p.2.val) * hq

NewTheorem TextII.ratMulLeft

Conclusion "
### 証明を振り返る
第二の分数の表し方を変えても、積の交差積には第一の分数から同じ因子が現れます。第二の分数の同値性がそのまま使えます。
"

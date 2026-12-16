import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 29
Title "発展：有理数の乗法と第一代表元"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

式を整理して `p.1 * q.1 * (↑p'.2 * ↑q.2) = ↑p.2 * ↑q.2 * (p'.1 * q.1)` という形で考えてみましょう。
"

/-- 発展：有理数の乗法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  Hint (strict := true) "仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint (strict := true) "代表元の乗法を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratMulPair]`"
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  Hint (strict := true) "仮定の交差積に第二の分子と分母を掛けます。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination ({q}.1 * {q}.2.val) * {hp}`"
  linear_combination (q.1 * q.2.val) * hp

NewDefinition TextII.ratMulPair
NewTheorem TextII.ratAddRespect

Conclusion "
### 証明を振り返る
積の代表元は分子同士、分母同士を掛けて作ります。第一の分数の交差積の等式に同じ因子を掛ければ、積も同値になります。
"

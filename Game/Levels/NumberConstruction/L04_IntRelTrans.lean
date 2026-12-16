import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 4
Title "整数の関係：推移性"

Introduction "
組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

中間の代表元の成分を消去することで推移性を示します。整数の引き算はまだ使いません。
"

/-- 整数の関係：推移性。 -/
Statement (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  Hint (strict := true) "第一の等式を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {hpq}`"
  rw [TextII.intRel_iff] at hpq
  Hint (strict := true) "第二の等式を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {hqr}`"
  rw [TextII.intRel_iff] at hqr
  Hint (strict := true) "目標の等式を明示します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "共通の項を消去します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRelSymm

Conclusion "
### 紙の証明
三つの組を (a,b), (c,d), (e,f) とする。a+d = b+c と c+f = d+e を足し、両辺の共通項 c+d を消去すれば a+f = b+e が残る。したがって最初と最後の組も同値である。
"

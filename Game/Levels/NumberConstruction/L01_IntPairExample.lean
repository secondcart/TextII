import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 1
Title "形式的な差の同値性"

Introduction "
組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel (3, 1) (5, 3)` です。
"

/-- 形式的な差の同値性。 -/
Statement : TextII.intRel (3, 1) (5, 3) := by
  Hint (strict := true) "同値関係を自然数の等式に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "両辺を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.intRel
NewTheorem TextII.intRel_iff

Conclusion "
### 証明を振り返る
(3, 1) と (5, 3) はどちらも差 2 を表します。交差和を比べても 3 + 3 = 1 + 5 となり、自然数の足し算だけで同じ整数だと確かめられます。
"

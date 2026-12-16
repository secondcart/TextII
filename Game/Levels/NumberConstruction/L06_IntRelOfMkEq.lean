import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 6
Title "商型の等号から同値関係"

Introduction "
組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel p q` です。
"

/-- 商型の等号から同値関係。 -/
Statement (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  Hint (strict := true) "商型の等号を同値関係へ戻します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.exact {h}`"
  exact Quotient.exact h

NewTheorem TextII.intMkEqOfRel

Conclusion "
### 証明を振り返る
商型で二つの整数が等しければ、もとの二組は同値です。これで整数の等号から自然数の交差和の等式に戻れます。
"

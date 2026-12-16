import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 2
Title "整数の関係：反射性"

Introduction "
組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel p p` です。
"

/-- 整数の関係：反射性。 -/
Statement (p : TextII.IntPair) : TextII.intRel p p := by
  Hint (strict := true) "定義や等式を使って、目標を `{p}.1 + {p}.2 = {p}.2 + {p}.1` の形に整えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "目標は `{p}.1 + {p}.2 = {p}.2 + {p}.1` です。加法の交換法則です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Nat.add_comm {p}.1 {p}.2`"
  exact Nat.add_comm p.1 p.2

NewDefinition TextII.IntPair
NewTheorem TextII.intPairExample Nat.add_comm

Conclusion "
### 証明を振り返る
同じ組を両側に置くと、交差和の条件は二成分を足す順序を交換した等式です。自然数の加法の交換法則が反射性を与えます。
"

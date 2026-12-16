import Game.Topics.Sets

World "Sets"
Level 16
Title "混合集合：数の符号の所属"

Introduction "
C は数1と一点集合(1)を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を TextII.Obj という型にまとめます。mixedC は num 1 と single (num 1) の集合です。一般の集合論の実装ではありません。
"

/-- 混合集合：数の符号の所属。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedC := by
  Hint (strict := true) "mixedC の定義を見て、数 1 を表す対象そのものが列挙されているか確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedC]`"
  simp [TextII.mixedC]

NewDefinition TextII.Obj TextII.mixedC

Conclusion "
### 証明を振り返る
mixedC に列挙した一方は数 1 の符号です。もう一方は数 1 を一重に包んだ符号で、二つは異なる対象です。
"

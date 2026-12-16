import Game.Topics.Sets

World "Sets"
Level 16
Title "混合集合：数の符号の所属"

Introduction "
教科書の C は数1と一点集合(1)を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を TextII.Obj という型にまとめます。mixedC は num 1 と single (num 1) の集合です。一般の集合論の実装ではありません。
"

/-- 混合集合：数の符号の所属。表示された命題を証明してください。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedC := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedC]` で定義と所属条件を簡約します。"
  simp [TextII.mixedC]

NewDefinition TextII.Obj TextII.mixedC

Conclusion "
num 1 は整数1を表す符号で、mixedC の元です。
"

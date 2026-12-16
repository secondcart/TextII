import Game.Topics.Sets

World "Sets"
Level 17
Title "混合集合：一点集合の符号の所属"

Introduction "
Obj.single (Obj.num 1) は一点集合の符号です。実際の Set Obj 型の一点集合とは別の対象です。
"

/-- 混合集合：一点集合の符号の所属。表示された命題を証明してください。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedC]` で二番目の元への所属を示します。"
  simp [TextII.mixedC]

Conclusion "
数の符号と集合の符号を同じ Obj 型の元として扱えます。
"

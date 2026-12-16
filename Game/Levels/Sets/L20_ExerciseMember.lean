import Game.Topics.Sets

World "Sets"
Level 20
Title "演習6.3(1)：数の所属"

Introduction "
教科書の A は数1と2の集合です。mixedA はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてから証明してください。
"

/-- 演習6.3(1)：数の所属。表示された命題を証明してください。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedA := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedA]` で定義を展開します。"
  simp [TextII.mixedA]

NewDefinition TextII.mixedA

Conclusion "
1 は A の元です。
"

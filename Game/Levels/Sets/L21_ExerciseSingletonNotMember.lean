import Game.Topics.Sets

World "Sets"
Level 21
Title "演習6.3(2)：一点集合は元ではない"

Introduction "
A の元は数の符号だけです。一点集合の符号は num コンストラクタで作られた対象と異なります。
"

/-- 演習6.3(2)：一点集合は元ではない。表示された命題を証明してください。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedA]` で二つの数の符号と異なることを確かめます。"
  simp [TextII.mixedA]

Conclusion "
一点集合は A の元ではありません。符号化によって型エラーではなく偽の所属命題として扱えます。
"

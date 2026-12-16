import Game.Topics.Sets

World "Sets"
Level 24
Title "演習6.3(5)：空集合は元ではない"

Introduction "
空集合の符号は A の二つの元のどちらでもありません。前問の包含とは異なる命題です。
"

/-- 演習6.3(5)：空集合は元ではない。表示された命題を証明してください。 -/
Statement : TextII.Obj.empty ∉ TextII.mixedA := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedA]` で空集合の符号が数の符号と異なることを示します。"
  simp [TextII.mixedA]

Conclusion "
空集合は A の部分集合ですが元ではありません。今回の五つの演習は、真・偽・真・真・偽です。
"

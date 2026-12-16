import Game.Topics.Sets

World "Sets"
Level 23
Title "演習6.3(4)：空集合の包含"

Introduction "
空集合はどの集合にも含まれます。先ほど証明した一般の定理を具体的な集合に適用します。
"

/-- 演習6.3(4)：空集合の包含。表示された命題を証明してください。 -/
Statement : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.emptySubset TextII.mixedA` で一般の定理を適用します。"
  exact TextII.emptySubset TextII.mixedA

Conclusion "
空集合は A の部分集合です。空集合が A の元であるという意味ではありません。
"

import Game.Topics.Sets

World "Sets"
Level 24
Title "空集合は元ではない"

Introduction "
空集合の符号は A の二つの元のどちらでもありません。前問の包含とは異なる命題です。

ここで示すのは `TextII.Obj.empty ∉ TextII.mixedA` です。
"

/-- 空集合は元ではない。 -/
Statement : TextII.Obj.empty ∉ TextII.mixedA := by
  Hint (strict := true) "空集合を表す一つの対象を調べています。mixedA に並ぶ二つの数の符号との違いを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedA]`"
  simp [TextII.mixedA]

Conclusion "
### 紙の証明
空集合を表す記号は、列挙したどの候補とも一致しません。したがってその記号は元ではありません。空集合を部分集合として含むこととは両立します。
"

import Game.Topics.Sets

World "Sets"
Level 22
Title "演習6.3(3)：一点集合は部分集合"

Introduction "
一点集合は A の元ではありませんが、その唯一の元である数1は A の元です。所属と包含を区別します。
"

/-- 演習6.3(3)：一点集合は部分集合。表示された命題を証明してください。 -/
Statement : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で左の集合の任意の元を取ります。"
  intro x hx
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_singleton_iff] at {hx}` で等号に変えます。"
  rw [Set.mem_singleton_iff] at hx
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst {x}` で唯一の元に置き換えます。"
  subst x
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedA]` で所属を示します。"
  simp [TextII.mixedA]

Conclusion "
一点集合は A の部分集合です。左辺は Set Obj 型です。
"

import Game.Topics.Sets

World "Sets"
Level 19
Title "混合集合：二重の一点集合に対応する部分集合"

Introduction "
前問と対になります。ここで左辺は Obj の符号そのものではなく、その符号を唯一の元とする Set Obj です。包含は元の所属を示すことです。
"

/-- 混合集合：二重の一点集合に対応する部分集合。表示された命題を証明してください。 -/
Statement : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で左の一点集合の元を取ります。"
  intro x hx
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_singleton_iff] at {hx}` で元が唯一の要素と等しいことを示します。"
  rw [Set.mem_singleton_iff] at hx
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst {x}` で置き換えます。"
  subst x
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedC]` で所属を確認します。"
  simp [TextII.mixedC]

Conclusion "
教科書の二重の一点集合は C の部分集合ですが元ではない、という違いを二つの形式化で確認しました。
"

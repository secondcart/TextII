import Game.Topics.Sets

World "Sets"
Level 18
Title "混合集合：二重の一点集合は元ではない"

Introduction "
二重の一点集合の符号は mixedC の二つの元のどちらとも異なります。Obj の異なるコンストラクタは等しくなく、single の等号は中身の等号に帰着します。
"

/-- 混合集合：二重の一点集合は元ではない。表示された命題を証明してください。 -/
Statement : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp [TextII.mixedC]` で所属の否定を確認します。"
  simp [TextII.mixedC]

Conclusion "
二重の一点集合の符号は元ではありません。一方、single (num 1) を唯一の元とする実際の一点集合は mixedC の部分集合です。
"

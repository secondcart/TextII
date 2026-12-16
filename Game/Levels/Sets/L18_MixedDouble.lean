import Game.Topics.Sets

World "Sets"
Level 18
Title "混合集合：二重の一点集合は元ではない"

Introduction "
二重の一点集合の符号は mixedC の二つの元のどちらとも異なります。Obj の異なるコンストラクタは等しくなく、single の等号は中身の等号に帰着します。
"

/-- 混合集合：二重の一点集合は元ではない。 -/
Statement : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  Hint (strict := true) "二重に包んだ対象は、数 1 とも、一重に包んだ対象とも異なります。二つの候補を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedC]`"
  simp [TextII.mixedC]

Conclusion "
### 証明を振り返る
mixedC に挙げたのは数 1 の符号と一重に包んだ符号だけです。二重に包むと、どちらとも異なる第三の対象になります。
"

import Game.Topics.Sets

World "Sets"
Level 17
Title "混合集合：一点集合の符号の所属"

Introduction "
Obj.single (Obj.num 1) は一点集合の符号です。実際の Set Obj 型の一点集合とは別の対象です。
"

/-- 混合集合：一点集合の符号の所属。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  Hint (strict := true) "今度の対象は数 1 を一重に包んだものです。mixedC の二つ目の元と比較しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedC]`"
  simp [TextII.mixedC]

Conclusion "
### 証明を振り返る
数 1 を一重に包んだ符号は mixedC の第二の元です。数そのものと、数を含む一元集合を区別するために二種類の符号を使いました。
"

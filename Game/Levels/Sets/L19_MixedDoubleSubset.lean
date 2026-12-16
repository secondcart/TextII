import Game.Topics.Sets

World "Sets"
Level 19
Title "混合集合：二重の一点集合に対応する部分集合"

Introduction "
前問と対になります。ここで左辺は Obj の符号そのものではなく、その符号を唯一の元とする Set Obj です。包含は元の所属を示すことです。
"

/-- 混合集合：二重の一点集合に対応する部分集合。 -/
Statement : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  Hint (strict := true) "左の集合の任意の元を取り、mixedC にも入ることを目指します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "一元集合に属するという仮定から、元が一重に包んだ 1 と等しいことが分かります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_singleton_iff] at {hx}`"
  rw [Set.mem_singleton_iff] at hx
  Hint (strict := true) "任意に取った元を、分かったばかりの具体的な対象で置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "mixedC の定義を開くと、その対象は二番目に並んでいます。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedC]`"
  simp [TextII.mixedC]

Conclusion "
### 証明を振り返る
左の集合の唯一の元は一重に包んだ 1 の符号で、mixedC の元です。左の集合全体が mixedC の部分集合であることと、左の集合を表す符号が mixedC の元であることは別の主張です。
"

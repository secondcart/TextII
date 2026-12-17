import Game.Doc.Support
import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 5
Title "片方が一元集合なら全射になる"

Introduction "
一般には全射でないという主張は、すべての場合で全射でないという主張ではありません。空の型の場合も全射です。
"

/-- 片方が一元集合なら全射になる。 -/
Statement (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  Hint "任意の終域の集合を取ります。"
  Hint (hidden := true) "入力例　`intro C`"
  intro C
  Hint "第一成分は唯一の元なので第二成分の条件を取り出します。"
  Hint (hidden := true) "入力例　`refine ⟨(Set.univ, \{b : {β} | ((), b) ∈ {C}}), ?_⟩`"
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint "順序対を二つの元に分解します。"
  Hint (hidden := true) "入力例　`intro p`"
  intro p
  Hint "順序対の成分を取り出します。"
  Hint (hidden := true) "入力例　`rcases {p} with ⟨a,b⟩`"
  rcases p with ⟨a,b⟩
  Hint "`Unit` の元は一つしかありません。"
  Hint (hidden := true) "入力例　`cases {a}`"
  cases a
  Hint "直積と逆方向の所属条件を具体化します。"
  Hint (hidden := true) "入力例　`simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]`"
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  Hint "全体集合への所属を整理します。"
  Hint (hidden := true) "入力例　`simp`"
  simp

NewTheorem TextII.productMapNotSurj Set.mem_prod

Conclusion "
### 証明を振り返る
第一成分が一通りなら、どの部分集合も第二成分の候補を集めるだけで復元できます。第一成分の全体集合とその候補の直積です。
"

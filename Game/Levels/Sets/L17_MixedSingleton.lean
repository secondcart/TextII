import Game.Topics.Sets

World "Sets"
Level 17
Title "混合集合：一点集合の符号の所属"

Introduction "
`Obj.single (Obj.num 1)` は一点集合の符号です。実際の `Set Obj` 型の一点集合とは別の対象です。
"

/-- 混合集合：一点集合の符号の所属。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  Hint "`TextII.mixedC` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedC`"
  unfold TextII.mixedC
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "一重に包んだ符号と一致する等号の側を選びましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "今の等号では両辺が同じ符号です。反射性を使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
数 1 を一重に包んだ符号は `TextII.mixedC` の第二の元です。数そのものと一点集合の符号を区別し、表示された選言の右側の等号を証明しました。
"

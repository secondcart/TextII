import Game.Topics.Sets

World "Sets"
Level 23
Title "空集合の包含"

Introduction "
空集合はどの集合にも含まれます。先ほど証明した一般の定理を具体的な集合に適用します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 空集合の包含。 -/
Statement : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  Hint (strict := true) "空集合がどの集合にも含まれるという結果を、対象の集合 mixedA に使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.emptySubset TextII.mixedA`"
  exact TextII.emptySubset TextII.mixedA

Conclusion "
### 紙の証明
空集合の元 x を仮定すると、空集合の定義に矛盾します。したがって、空集合に属しながら右辺に属さない反例は存在せず、包含が成り立ちます。
"

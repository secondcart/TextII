import Game.Topics.CardinalityBijections

open Set
open scoped Classical

World "CardinalityBijections"
Level 15
Title "条件分岐：A* の中での値"

Introduction "
if ha : P then ... else ... は分岐内で条件の証明を利用できます。真の場合には dite_eq_left を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 条件分岐：A* の中での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  Hint (strict := true) "証明に依存する条件分岐を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.sbMap`"
  unfold TextII.sbMap
  Hint (strict := true) "{ha} により真の分岐を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [dite_eq_left {ha}]`"
  rw [dite_eq_left ha]

NewTheorem TextII.sbOutsideRange dite_eq_left
NewDefinition TextII.sbMap

Conclusion "
### 証明を振り返る
A* の中では順方向の f を使うと決めました。この範囲の二元が同じ値に写るかは、元の f の単射性で判定できます。
"

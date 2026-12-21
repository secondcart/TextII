import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 15
Title "条件分岐：A* の中での値"

Introduction "
第14問で外側でも行き先を用意できると分かりました。そこで写像 `TextII.sbMap f g` を定めます。内側では f で進み、外側では g を逆にたどります。

`if ha : P then … else …` では、真の枝で `ha : P`、偽の枝で `ha : ¬ P` を使えます。内側にいると分かっているとき、どちらの枝が残りますか。
"

/-- 条件分岐：A* の中での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  Hint "証明に依存する条件分岐を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.sbMap`"
  unfold TextII.sbMap
  Hint "{ha} により真の分岐を選びます。"
  Hint (hidden := true) "入力例　`rw [dite_eq_left {ha}]`"
  rw [dite_eq_left ha]

NewTheorem TextII.sbOutsideRange dite_eq_left
NewDefinition TextII.sbMap

Conclusion "
### 証明を振り返る
写像の定義は、任意の点について `A*` に属するかどうかを排中律で分けます。ここでは所属の証明があるので、`dite_eq_left` に渡すと値が `f a` に定まります。
"

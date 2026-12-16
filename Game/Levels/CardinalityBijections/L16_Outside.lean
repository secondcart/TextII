import Game.Topics.CardinalityBijections

open Set
open scoped Classical

World "CardinalityBijections"
Level 16
Title "条件分岐：A* の外での値"

Introduction "
偽の場合は g の原像を選びます。Classical.choose_spec により原像が条件を満たすことを得ます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 条件分岐：A* の外での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  Hint (strict := true) "条件分岐を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.sbMap`"
  unfold TextII.sbMap
  Hint (strict := true) "偽の分岐を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [dite_eq_right {ha}]`"
  rw [dite_eq_right ha]
  Hint (strict := true) "選んだ原像の性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Classical.choose_spec (TextII.sbOutsideRange {f} {g} {a} {ha})`"
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

NewTheorem dite_eq_right TextII.sbInside

Conclusion "
### 証明を振り返る
A* の外では g の原像を選ぶため、出力に g を作用させると必ず入力が戻ります。外側の枝ではこの復元式が使えます。
"

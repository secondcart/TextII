import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 16
Title "条件分岐：A* の外での値"

Introduction "
第15問の外側の枝では、第14問で存在を示した原像を `Classical.choose` で一つ選びます。その選んだ値が正しいことを、どんな等式で確かめられますか。
"

/-- 条件分岐：A* の外での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  Hint "条件分岐を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.sbMap`"
  unfold TextII.sbMap
  Hint "偽の分岐を選びます。"
  Hint (hidden := true) "入力例　`rw [dite_eq_right {ha}]`"
  rw [dite_eq_right ha]
  Hint "`Classical.choose` が選んだ元について、存在命題の条件を保証する定理はどれですか。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec (TextII.sbOutsideRange {f} {g} {a} {ha})`"
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

NewTheorem dite_eq_right TextII.sbInside

Conclusion "
### 証明を振り返る
`dite_eq_right` で外側の枝を取り出します。原像を選ぶところでは選択公理を使い、`Classical.choose_spec` でその原像を g で送ると a に戻ることを確認します。この段階では原像が一つだけとは仮定していません。
"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 17
Title "単射性：両方とも内側"

Introduction "
第15・16問の二つの計算規則を使って、出力の重複が起きないことを確かめます。両方の入力が内側なら、どの写像の単射性を使えますか。
"

/-- 単射性：両方とも内側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint "二つの値を {f} の値に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.sbInside {f} {g} {a} {ha}, TextII.sbInside {f} {g} {b} {hb}] at {heq}`"
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  Hint "目標は `{a} = {b}` です。{f} の単射性を適用します。"
  Hint (hidden := true) "入力例　`exact {hf} {heq}`"
  exact hf heq

NewTheorem TextII.sbOutside

Conclusion "
### 紙の証明
内側の a と b は、それぞれ `f a` と `f b` に写ります。二つの出力が等しければ f の単射性によって `a = b` です。
"

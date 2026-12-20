import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 28
Title "像の逆像への包含"

Introduction "
入力の集合 S から出発して、像を取り、その逆像を取ります。最初に S にいた x が、往復の途中で失われることはあるでしょうか。
"

/-- 像の逆像への包含。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  Hint "{S} の任意の元 x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "第2問の像への所属の定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.imageIntro {f} {S} {x} {hx}`"
  exact TextII.imageIntro f S x hx

NewTheorem TextII.imageIntro

Conclusion "
### 紙の証明
S に属する任意の x について、x 自身を証人にすれば f(x) は S の像に属します。したがって x はその逆像に入ります。この包含に単射性は必要ありません。
"

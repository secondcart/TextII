import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 24
Title "全射性の準備：g(b) が外側の場合"

Introduction "外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。"

/-- 全射性の準備：g(b) が外側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint "g b を原像の候補にします。"
  refine ⟨g b, ?_⟩
  Hint "g を適用した値の等号に帰着します。"
  apply hg
  Hint "外側の計算規則を使います。"
  exact TextII.sbOutside f g (g b) hb

NewTheorem TextII.sbSurjInside

Conclusion "ここで証明した内容を次の問題でも利用します。"

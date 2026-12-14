import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 23
Title "全射性の準備：g(b) が中側の場合"

Introduction "一つ前の段階から得られる a を証人とします。"

/-- 全射性の準備：g(b) が中側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint "A* の元で f a = b となる証人を得ます。"
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  Hint "この a を写像の原像として選びます。"
  refine ⟨a, ?_⟩
  Hint "中側の計算規則で f a に書き換えます。"
  rw [TextII.sbInside f g a ha]
  Hint "f a = b は既に証明されています。"
  exact heq

NewTheorem TextII.sbStepBack

Conclusion "ここで証明した内容を次の問題でも利用します。"

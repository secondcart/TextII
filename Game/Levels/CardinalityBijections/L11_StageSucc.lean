import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 11
Title "定理18.3：次の段階の定義"

Introduction "Aₙ₊₁ は Aₙ に f を適用してから g を適用した像です。"

/-- 定理18.3：次の段階の定義。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  Hint "sbStage の後続の場合の定義を使います。"
  rfl

Conclusion "ここで証明した内容を次の問題でも利用します。"

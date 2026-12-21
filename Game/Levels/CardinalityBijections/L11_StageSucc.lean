import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 11
Title "次の段階の定義"

Introduction "
第10問の出発点から一往復すると、どの型に戻りますか。第 n 段階全体を動かしたときの行き先を、合成と像の記号で読みましょう。
"

/-- 次の段階の定義。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  Hint "後続の段階に対する `TextII.sbStage` の定義を確認しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
第 n 段階の各点を f で送り、さらに g で戻します。こうして得られるすべての点を次の段階と定めるので、Aₙ₊₁ は `g ∘ f` による Aₙ の像です。
"

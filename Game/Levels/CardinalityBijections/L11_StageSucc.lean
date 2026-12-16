import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 11
Title "次の段階の定義"

Introduction "
B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

Aₙ₊₁ は Aₙ に f を適用してから g を適用した像です。
"

/-- 次の段階の定義。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  Hint (strict := true) "sbStage の後続の場合の定義を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
第 n 段階のすべての点を f で送り、続いて g で戻す。そのように得られる点の全体を次の段階と定めたので、第 n+1 段階は合成写像 g ∘ f による第 n 段階の像である。
"

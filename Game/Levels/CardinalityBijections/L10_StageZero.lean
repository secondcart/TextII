import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 10
Title "出発点の定義"

Introduction "
B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

g の像に属さない元を A₀ とします。g を逆向きに利用できない元です。
"

/-- 出発点の定義。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  Hint (strict := true) "A₀ の定義を展開すると両辺は同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.sbStage

Conclusion "
### 紙の証明
第 0 段階は g の像の補集合と定めた。したがって a が第 0 段階に入ることは、g(b) = a を満たす b が一つもないことと同値である。
"

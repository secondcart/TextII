import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 10
Title "定理18.3：出発点の定義"

Introduction "g の像に属さない元を A₀ とします。g を逆向きに利用できない元です。"

/-- 定理18.3：出発点の定義。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  Hint "A₀ の定義を展開すると両辺は同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.sbStage

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 A₀ の定義を展開すると両辺は同じです。 Lean：`rfl`"

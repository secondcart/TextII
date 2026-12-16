import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 12
Title "定理18.3：すべての段階の和集合"

Introduction "A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。"

/-- 定理18.3：すべての段階の和集合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  Hint "A* の定義を展開します。"
  Hint (hidden := true) "入力例：`change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n`。変数名は画面に合わせてください。"
  change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n
  Hint "和集合への所属の定理を使います。"
  Hint (hidden := true) "入力例：`exact Set.mem_iUnion`。変数名は画面に合わせてください。"
  exact Set.mem_iUnion

NewDefinition TextII.sbStar

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 A* の定義を展開します。 Lean：`change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n`\n2. 得られた証明を現在の結論に適用する。 和集合への所属の定理を使います。 Lean：`exact Set.mem_iUnion`"

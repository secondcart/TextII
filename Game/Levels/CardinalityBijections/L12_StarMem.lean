import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 12
Title "定理18.3：すべての段階の和集合"

Introduction "A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。"

/-- 定理18.3：すべての段階の和集合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  Hint "A* の定義を展開します。"
  change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n
  Hint "和集合への所属の定理を使います。"
  exact Set.mem_iUnion

NewDefinition TextII.sbStar

Conclusion "ここで証明した内容を次の問題でも利用します。"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 12
Title "すべての段階の和集合"

Introduction "
ある点が `A*` に入ることを示すには、すべての段階を調べる必要がありますか。第8回で学んだ添字付き和集合の所属条件を使いましょう。
"

/-- すべての段階の和集合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  Hint "添字付き和集合への所属を存在命題にする定理を思い出しましょう。"
  Hint (hidden := true) "入力例　`exact Set.mem_iUnion`"
  exact Set.mem_iUnion

NewDefinition TextII.sbStar

Conclusion "
### 紙の証明
`A*` はすべての Aₙ の和集合です。したがって a が `A*` に入ることと、a を含む段階が少なくとも一つ存在することは同値です。複数の段階に現れる可能性を排除する必要はありません。
"

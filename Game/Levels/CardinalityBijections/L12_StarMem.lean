import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 12
Title "すべての段階の和集合"

Introduction "
B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。
"

/-- すべての段階の和集合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  Hint (strict := true) "和集合への所属の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_iUnion`"
  exact Set.mem_iUnion

NewDefinition TextII.sbStar

Conclusion "
### 紙の証明
各段階の和集合を取っているので、そこに入るためには、少なくとも一つの段階に入ればよい。逆に和集合の任意の元について、所属する段階の番号が少なくとも一つ存在する。
"

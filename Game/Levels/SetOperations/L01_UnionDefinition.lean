import Game.Topics.SetOperations

World "SetOperations"
Level 1
Title "和集合の定義"

Introduction "
和集合は少なくとも一方に属する元の集合です。A と B の両方に属する元は、和集合に入るでしょうか。第2回で学んだ選言の意味を思い出しましょう。
"

/-- 和集合の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  Hint "「少なくとも一方」の所属を表す論理記号を思い出しましょう。左辺を定義までたどると右辺と比べられますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
和集合は二つの所属の選言に対応します。A と B の両方に属する元も「少なくとも一方」という条件を満たします。
"

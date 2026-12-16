import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 1
Title "限定された集合形成：所属条件"

Introduction "
既にある集合 A の中から条件 P を満たす元だけを集めます。所属条件は A への所属と P の連言です。
"

/-- 限定された集合形成：所属条件。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  Hint (strict := true) "定義を展開すると同値の両辺は同じ命題になります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.restrictSet

Conclusion "
### 証明を振り返る
A の中から条件 P で絞ると、残る元 x には x ∈ A と P x の両方が必要です。集合形成の範囲が前半に明示されています。
"

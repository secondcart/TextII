import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 1
Title "集合を条件で絞るときの所属"

Introduction "
出席者のうち、レポートを提出した人だけを集めます。提出した人は全員、この集まりに入るでしょうか。

出席者の集合を `A : Set α`、提出したという条件を `P : α → Prop` とします。`TextII.restrictSet A P` は `{x | x ∈ A ∧ P x}` を表します。
"

/-- 集合を条件で絞るときの所属。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  Hint "`TextII.restrictSet` の定義を読むと、左辺の所属条件と右辺の間に違いはありますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.restrictSet

NewTheorem TextII.memRestrictSet
DisabledTheorem TextII.memRestrictSet

Conclusion "
### 証明を振り返る
欠席して提出した人は入りません。`x ∈ A` は調べる範囲を決め、`P x` はその中から誰を残すかを決めます。両方を満たすことを連言で表しました。
"

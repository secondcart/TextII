import Game.Topics.OrderRelations

World "OrderRelations"
Level 22
Title "集合に属する上限なら最大元"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上限が集合の元であるという条件を加えます。
"

/-- 集合に属する上限なら最大元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  Hint (strict := true) "所属と上界性が最大元の定義そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hmem}, {hs}.1⟩`"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.greatestSup

Conclusion "
### 証明を振り返る
上限はもともと全要素以上です。上限自身が集合に属すれば、最大元に必要な二条件がそろいます。
"

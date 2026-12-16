import Game.Topics.OrderRelations

World "OrderRelations"
Level 24
Title "集合に属する下限なら最小元"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下限が集合に属するとき最小元です。
"

/-- 集合に属する下限なら最小元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  Hint (strict := true) "所属と下界性が最小元の定義です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hmem}, {hs}.1⟩`"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.leastInf

Conclusion "
### 証明を振り返る
下限はすべての元以下です。その値が集合内で実現されていれば、集合の中で最も小さい元になります。
"

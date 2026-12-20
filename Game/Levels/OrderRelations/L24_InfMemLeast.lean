import Game.Topics.OrderRelations

World "OrderRelations"
Level 24
Title "集合に属する下限なら最小元"

Introduction "
第22問を下限について言い換えます。下限の定義のうち、最小元の証明にはどの部分があれば十分でしょうか。
"

/-- 集合に属する下限なら最小元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  Hint "所属と下界性が最小元の定義です。"
  Hint (hidden := true) "入力例　`exact ⟨{hmem}, {hs}.1⟩`"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.leastInf

Conclusion "
### 証明を振り返る
下限はすべての元以下です。その値が集合内で実現されていれば、集合の中で最も小さい元になります。
"

import Game.Topics.OrderRelations

World "OrderRelations"
Level 22
Title "集合に属する上限なら最大元"

Introduction "
第21問の逆を考えます。上限 s が上界であることは分かっています。最大元の二つの条件のうち、まだ足りないのはどちらでしょうか。
"

/-- 集合に属する上限なら最大元。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  Hint "所属と上界性が最大元の定義そのものです。"
  Hint (hidden := true) "入力例　`exact ⟨{hmem}, {hs}.1⟩`"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.greatestSup

Conclusion "
### 証明を振り返る
上限はもともと全要素以上です。上限自身が集合に属すれば、最大元に必要な二条件がそろいます。
"

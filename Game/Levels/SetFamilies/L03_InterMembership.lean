import Game.Topics.SetFamilies

World "SetFamilies"
Level 3
Title "添字付き共通部分の所属条件"

Introduction "
共通部分の元はすべての添字に対応する集合に属します。二項の連言を全称量化へ一般化したものです。
"

/-- 添字付き共通部分の所属条件。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  Hint (strict := true) "共通部分ではどの添字を選んでも x が入る必要があります。所属を全称命題に直す同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_iInter`"
  exact Set.mem_iInter

NewTheorem Set.mem_iInter

Conclusion "
### 証明を振り返る
共通部分の所属条件は、添字をどれに変えても同じ元が入っていることです。添字を一つ指定するたびに、その集合への所属の証明を得られます。
"

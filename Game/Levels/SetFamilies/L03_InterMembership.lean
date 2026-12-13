import Game.Topics.SetFamilies

World "SetFamilies"
Level 3
Title "添字付き共通部分の所属条件"

Introduction "共通部分の元はすべての添字に対応する集合に属します。二項の連言を全称量化へ一般化したものです。"

/-- 添字付き共通部分の所属条件。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  Hint "`exact Set.mem_iInter` で所属条件の定理を使います。"
  exact Set.mem_iInter

NewTheorem Set.mem_iInter

Conclusion "添字付き集合演算では rfl に頼らず、所属条件を変換する定理を使います。"

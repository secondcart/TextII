import Game.Topics.SetFamilies

World "SetFamilies"
Level 6
Title "共通部分への所属：任意の添字"

Introduction "一つの添字だけでは足りません。任意の添字に対する所属条件を示します。"

/-- 共通部分への所属：任意の添字。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  Hint "`rw [Set.mem_iInter]` で全称量化へ変換します。"
  rw [Set.mem_iInter]
  Hint "`intro i` で任意の添字を取ります。"
  intro i
  Hint "`exact {h} {i}` で全称命題を適用します。"
  exact h i

Conclusion "全称量化の導入と適用が、共通部分の証明につながります。"

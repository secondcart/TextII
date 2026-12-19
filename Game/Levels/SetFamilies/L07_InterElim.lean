import Game.Topics.SetFamilies

World "SetFamilies"
Level 7
Title "共通部分の所属を特定の添字に適用する"

Introduction "
すべての添字で所属しているという仮定を、指定された一つの添字に適用します。第4回で学んだ全称命題の使い方です。
"

/-- 共通部分の所属を特定の添字に適用する。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  Hint "共通部分への所属を、すべての集合に入るという仮定に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter] at {hx}`"
  rw [Set.mem_iInter] at hx
  Hint "すべての添字についての主張から、j 番目の場合だけを取り出します。"
  Hint (hidden := true) "入力例　`exact {hx} {j}`"
  exact hx j

Conclusion "
### 紙の証明
x が集合族の共通部分に属するということは、どの添字 i に対しても x が A i に入るということです。そこで i に j を代入すれば求める所属が従います。
"

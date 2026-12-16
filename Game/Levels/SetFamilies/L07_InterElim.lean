import Game.Topics.SetFamilies

World "SetFamilies"
Level 7
Title "共通部分の所属を特定の添字に適用する"

Introduction "
すべての集合に属しているので、指定された j に対応する集合にも属します。

ここで示すのは `x ∈ A j` です。
"

/-- 共通部分の所属を特定の添字に適用する。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  Hint (strict := true) "共通部分への所属を、すべての集合に入るという仮定に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iInter] at {hx}`"
  rw [Set.mem_iInter] at hx
  Hint (strict := true) "すべての添字についての主張から、j 番目の場合だけを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx} {j}`"
  exact hx j

Conclusion "
### 紙の証明
x が集合族の共通部分に属するということは、どの添字 i に対しても x が A(i) に入るということである。そこで i に j を代入するだけで求める所属が従う。
"

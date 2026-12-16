import Game.Topics.SetFamilies

World "SetFamilies"
Level 8
Title "各集合は和集合に含まれる"

Introduction "
包含の定義から、A j の任意の元が和集合に属することを示します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 各集合は和集合に含まれる。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  Hint (strict := true) "j 番目の集合から元を一つ取り、和集合に移します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "移す先の条件は、どれか一つの集合にその元が入ることです。存在記号で表します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iUnion]`"
  rw [Set.mem_iUnion]
  Hint (strict := true) "元を取り出した集合の添字 j 自身を証人にできます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{j}, {hx}⟩`"
  exact ⟨j, hx⟩

Conclusion "
### 紙の証明
A(j) の任意の元 x を取る。x を含む集合がこの族の中に一つあることは、A(j) 自身を挙げれば分かる。したがって x は族の和集合に属し、求める包含が従う。
"

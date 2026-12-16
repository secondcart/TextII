import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 32
Title "二つのブロックへの所属条件"

Introduction "
二つのブロックは {1,3} と {2,4} です。これらは自然数全体を覆いません。ここでは同じブロックに入る条件だけを調べます。
"

/-- 二つのブロックへの所属条件。 -/
Statement (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  Hint (strict := true) "双方向を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{a} と {b} が同じブロックに属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "共通のブロック S を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨S, hS, ha, hb⟩`"
  rcases h with ⟨S, hS, ha, hb⟩
  Hint (strict := true) "{S} が奇数ブロックまたは偶数ブロックに等しいことを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_blocks] at {hS}`"
  rw [TextII.mem_blocks] at hS
  Hint (strict := true) "二つのブロックに場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hS} with {hS} | {hS}`"
  rcases hS with hS | hS
  Hint (strict := true) "奇数ブロックに置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "最初の選言を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "二つの所属を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint (strict := true) "偶数ブロックに置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "二番目の選言を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "二つの所属を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint (strict := true) "逆方向の選言を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらのブロックに属するかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hb⟩`"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  Hint (strict := true) "奇数ブロックを証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.oddBlock, ?_, {ha}, {hb}⟩`"
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  Hint (strict := true) "blocks への所属を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_blocks]`"
  rw [TextII.mem_blocks]
  Hint (strict := true) "最初の等号を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "同じ集合の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "偶数ブロックを証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.evenBlock, ?_, {ha}, {hb}⟩`"
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  Hint (strict := true) "blocks への所属を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_blocks]`"
  rw [TextII.mem_blocks]
  Hint (strict := true) "二番目の等号を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "同じ集合の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.oddBlock TextII.evenBlock TextII.blocks
NewTheorem TextII.mod4Classes TextII.mem_blocks

Conclusion "
### 紙の証明
共通のブロック S を取ると、それは {1,3} または {2,4} なので、対応する二つの所属を得ます。逆にどちらか一方に両方の数が入れば、そのブロックを証人に選べます。
"

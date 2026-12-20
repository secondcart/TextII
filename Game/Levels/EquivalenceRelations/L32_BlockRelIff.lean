import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 32
Title "ブロック族が定める関係の所属条件"

Introduction "
`TextII.blocks` は `{1, 3}` と `{2, 4}` からなるブロック族です。`{1, 2, 3, 4}` を分けていますが、例えば 0 を覆わないため、台集合を ℕ とする `TextII.IsPartition` は満たしません。

`TextII.sameBlock` はどんな集合族にも定義できます。二つの自然数が共通のブロックに入る条件を、二つの候補に分けて書きましょう。
"

/-- ブロック族が定める関係の所属条件。 -/
Statement (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  Hint "双方向を証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{a} と {b} が同じブロックに属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "共通のブロック S を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨S, hS, ha, hb⟩`"
  rcases h with ⟨S, hS, ha, hb⟩
  Hint "{S} が奇数ブロックまたは偶数ブロックに等しいことを得ます。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_blocks] at {hS}`"
  rw [TextII.mem_blocks] at hS
  Hint "二つのブロックに場合分けします。"
  Hint (hidden := true) "入力例　`rcases {hS} with {hS} | {hS}`"
  rcases hS with hS | hS
  Hint "奇数ブロックに置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "最初の選言を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "二つの所属を組み合わせます。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint "偶数ブロックに置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "二番目の選言を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "二つの所属を組み合わせます。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint "逆方向の選言を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらのブロックに属するかで場合分けします。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hb⟩`"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  Hint "最初の枝の二つの所属に共通するブロックはどちらですか。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.oddBlock, ?_, {ha}, {hb}⟩`"
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  Hint "`blocks` への所属を展開します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_blocks]`"
  rw [TextII.mem_blocks]
  Hint "最初の等号を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "同じ集合の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "残った枝ではどちらのブロックが両方の元を含んでいますか。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.evenBlock, ?_, {ha}, {hb}⟩`"
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  Hint "`blocks` への所属を展開します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_blocks]`"
  rw [TextII.mem_blocks]
  Hint "二番目の等号を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "同じ集合の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.oddBlock TextII.evenBlock TextII.blocks
NewTheorem TextII.mod4Classes TextII.mem_blocks

Conclusion "
### 紙の証明
共通のブロック S は `{1, 3}` か `{2, 4}` なので、どちらか一方に二つの数がともに属します。逆に、両方を含む候補があればそれが共通のブロックです。例えば 0 はどちらにも入らず、自分自身とも関係しません。この関係は ℕ 全体では反射的でないことも分かります。
"

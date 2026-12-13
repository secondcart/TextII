import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 32
Title "演習11.9準備：二つのブロックへの所属条件"

Introduction "oddBlock は1,3、evenBlock は2,4を含みます。blocks は1,2,3,4の集合の分割ですが、自然数全体の分割ではありません。したがって IsPartition blocks を仮定せず、同じブロックに属する条件だけを扱います。"

/-- 演習11.9準備：二つのブロックへの所属条件。表示された命題を証明してください。 -/
Statement (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  Hint "双方向を証明します。"
  constructor
  Hint "a と b が同じブロックに属すると仮定します。"
  intro h
  Hint "共通のブロック S を取り出します。"
  rcases h with ⟨S, hS, ha, hb⟩
  Hint "S が奇数ブロックまたは偶数ブロックに等しいことを得ます。"
  simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  Hint "二つのブロックに場合分けします。"
  rcases hS with hS | hS
  Hint "奇数ブロックに置き換えます。"
  subst S
  Hint "最初の選言を選びます。"
  left
  Hint "二つの所属を組み合わせます。"
  exact ⟨ha, hb⟩
  Hint "偶数ブロックに置き換えます。"
  subst S
  Hint "二番目の選言を選びます。"
  right
  Hint "二つの所属を組み合わせます。"
  exact ⟨ha, hb⟩
  Hint "逆方向の選言を仮定します。"
  intro h
  Hint "どちらのブロックに属するかで場合分けします。"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  Hint "奇数ブロックを証人に選びます。"
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  Hint "blocks への所属を展開します。"
  change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock
  Hint "最初の等号を選びます。"
  left
  Hint "同じ集合の等号です。"
  rfl
  Hint "偶数ブロックを証人に選びます。"
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  Hint "blocks への所属を展開します。"
  change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock
  Hint "二番目の等号を選びます。"
  right
  Hint "同じ集合の等号です。"
  rfl

NewDefinition TextII.oddBlock TextII.evenBlock TextII.blocks

NewTheorem TextII.mod4Classes

Conclusion "二つのブロックのどちらかに双方が属することと同値です。"

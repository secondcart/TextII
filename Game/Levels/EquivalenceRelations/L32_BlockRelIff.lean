import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 32
Title "演習11.9準備：二つのブロックへの所属条件"

Introduction "oddBlock は1,3、evenBlock は2,4を含みます。blocks は1,2,3,4の集合の分割ですが、自然数全体の分割ではありません。したがって IsPartition blocks を仮定せず、同じブロックに属する条件だけを扱います。"

/-- 演習11.9準備：二つのブロックへの所属条件。表示された命題を証明してください。 -/
Statement (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  Hint "双方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "a と b が同じブロックに属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "共通のブロック S を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨S, hS, ha, hb⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨S, hS, ha, hb⟩
  Hint "S が奇数ブロックまたは偶数ブロックに等しいことを得ます。"
  Hint (hidden := true) "入力例：`simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS`。変数名は画面に合わせてください。"
  simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  Hint "二つのブロックに場合分けします。"
  Hint (hidden := true) "入力例：`rcases hS with hS | hS`。変数名は画面に合わせてください。"
  rcases hS with hS | hS
  Hint "奇数ブロックに置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "最初の選言を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "二つの所属を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨ha, hb⟩`。変数名は画面に合わせてください。"
  exact ⟨ha, hb⟩
  Hint "偶数ブロックに置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "二番目の選言を選びます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "二つの所属を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨ha, hb⟩`。変数名は画面に合わせてください。"
  exact ⟨ha, hb⟩
  Hint "逆方向の選言を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "どちらのブロックに属するかで場合分けします。"
  Hint (hidden := true) "入力例：`rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  Hint "奇数ブロックを証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.oddBlock, ?_, ha, hb⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  Hint "blocks への所属を展開します。"
  Hint (hidden := true) "入力例：`change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock`。変数名は画面に合わせてください。"
  change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock
  Hint "最初の等号を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "同じ集合の等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "偶数ブロックを証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.evenBlock, ?_, ha, hb⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  Hint "blocks への所属を展開します。"
  Hint (hidden := true) "入力例：`change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock`。変数名は画面に合わせてください。"
  change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock
  Hint "二番目の等号を選びます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "同じ集合の等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.oddBlock TextII.evenBlock TextII.blocks

NewTheorem TextII.mod4Classes

Conclusion "二つのブロックのどちらかに双方が属することと同値です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 双方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 a と b が同じブロックに属すると仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 共通のブロック S を取り出します。 Lean：`rcases h with ⟨S, hS, ha, hb⟩`\n4. 指定された規則で式を簡約する。 S が奇数ブロックまたは偶数ブロックに等しいことを得ます。 Lean：`simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS`\n5. 仮定を分解し、必要な証人や条件を取り出す。 二つのブロックに場合分けします。 Lean：`rcases hS with hS | hS`\n6. 等しい対象を置き換える。 奇数ブロックに置き換えます。 Lean：`subst S`\n7. 選言の左側を示す。 最初の選言を選びます。 Lean：`left`\n8. 得られた証明を現在の結論に適用する。 二つの所属を組み合わせます。 Lean：`exact ⟨ha, hb⟩`\n9. 等しい対象を置き換える。 偶数ブロックに置き換えます。 Lean：`subst S`\n10. 選言の右側を示す。 二番目の選言を選びます。 Lean：`right`\n11. 得られた証明を現在の結論に適用する。 二つの所属を組み合わせます。 Lean：`exact ⟨ha, hb⟩`\n12. 仮定を置くか、任意の対象を固定する。 逆方向の選言を仮定します。 Lean：`intro h`\n13. 仮定を分解し、必要な証人や条件を取り出す。 どちらのブロックに属するかで場合分けします。 Lean：`rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩`\n14. 現在のゴールに対応する証明操作を行う。 奇数ブロックを証人に選びます。 Lean：`refine ⟨TextII.oddBlock, ?_, ha, hb⟩`\n15. 定義上等しい具体的な式に読み替える。 blocks への所属を展開します。 Lean：`change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock`\n16. 選言の左側を示す。 最初の等号を選びます。 Lean：`left`\n17. 両辺が定義上等しいことを確認する。 同じ集合の等号です。 Lean：`rfl`\n18. 現在のゴールに対応する証明操作を行う。 偶数ブロックを証人に選びます。 Lean：`refine ⟨TextII.evenBlock, ?_, ha, hb⟩`\n19. 定義上等しい具体的な式に読み替える。 blocks への所属を展開します。 Lean：`change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock`\n20. 選言の右側を示す。 二番目の等号を選びます。 Lean：`right`\n21. 両辺が定義上等しいことを確認する。 同じ集合の等号です。 Lean：`rfl`"

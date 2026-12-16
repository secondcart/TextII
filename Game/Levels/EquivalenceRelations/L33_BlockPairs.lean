import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 33
Title "演習11.9：分割が定める関係を列挙する"

Introduction "二つのブロックから各4個の順序対が得られます。前問の定理で所属を展開し、第9ワールドの順序対の等号の定理を使います。"

/-- 演習11.9：分割が定める関係を列挙する。表示された命題を証明してください。 -/
Statement : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  Hint "関係を表す集合の等号に外延性を適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の順序対 p を取ります。"
  Hint (hidden := true) "入力例：`intro p`。変数名は画面に合わせてください。"
  intro p
  Hint "順序対を二つの成分に分けます。"
  Hint (hidden := true) "入力例：`rcases p with ⟨a, b⟩`。変数名は画面に合わせてください。"
  rcases p with ⟨a, b⟩
  Hint "左辺の集合の所属を関係に翻訳します。右辺は問題の列挙集合です。"
  Hint (hidden := true) "入力例：`change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ (\\{(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))`。変数名は画面に合わせてください。"
  change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))
  Hint "同じブロックに属する条件を前問の定理で展開します。"
  Hint (hidden := true) "入力例：`rw [TextII.blockRelIff]`。変数名は画面に合わせてください。"
  rw [TextII.blockRelIff]
  Hint "各所属を選言、順序対の等号を成分の等号の連言へ変換します。"
  Hint (hidden := true) "入力例：`simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]`。変数名は画面に合わせてください。"
  simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]
  Hint "残った自然数の等号と論理式の組み合わせを確認します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.blockRelIff

NewTheorem TextII.blockPairs

Conclusion "全8個の順序対が関係を満たすことと、それ以外がないことを一つの等号で示しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 関係を表す集合の等号に外延性を適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の順序対 p を取ります。 Lean：`intro p`\n3. 仮定を分解し、必要な証人や条件を取り出す。 順序対を二つの成分に分けます。 Lean：`rcases p with ⟨a, b⟩`\n4. 定義上等しい具体的な式に読み替える。 左辺の集合の所属を関係に翻訳します。右辺は問題の列挙集合です。 Lean：`change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))`\n5. 等式または同値を用いて書き換える。 同じブロックに属する条件を前問の定理で展開します。 Lean：`rw [TextII.blockRelIff]`\n6. 指定された規則で式を簡約する。 各所属を選言、順序対の等号を成分の等号の連言へ変換します。 Lean：`simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]`\n7. 整数・自然数の線形算術を確認する。 残った自然数の等号と論理式の組み合わせを確認します。 Lean：`omega`"

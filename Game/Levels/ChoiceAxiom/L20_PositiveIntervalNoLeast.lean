import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 20
Title "演習24.3(2)-B：半開区間には最小元がない"

Introduction "演習24.3(2)-B：半開区間には最小元がない。仮定と証明目標を確認しましょう。"

/-- 演習24.3(2)-B：半開区間には最小元がない。 -/
Statement : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  Hint "最小元が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro he`。変数名は画面に合わせてください。"
  intro he
  Hint "最小元と所属と最小性を取り出します。"
  Hint (hidden := true) "入力例：`rcases he with ⟨m, hm, hmin⟩`。変数名は画面に合わせてください。"
  rcases he with ⟨m, hm, hmin⟩
  Hint (strict := true) "半分も同じ集合に属することを示します。"
  Hint (hidden := true) "入力例：`have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm`。変数名は画面に合わせてください。"
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  Hint (strict := true) "最小性を半分の値に適用します。"
  Hint (hidden := true) "入力例：`have hle : m ≤ m / 2 := hmin (m / 2) hhalf`。変数名は画面に合わせてください。"
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  Hint "元の値は正です。"
  Hint (hidden := true) "入力例：`change 0 < m ∧ m ≤ 1 at hm`。変数名は画面に合わせてください。"
  change 0 < m ∧ m ≤ 1 at hm
  Hint "正の値が自分の半分以下になることはありません。"
  Hint (hidden := true) "入力例：`linarith [hm.1]`。変数名は画面に合わせてください。"
  linarith [hm.1]

NewTheorem TextII.positiveHalfMem

Conclusion "演習24.3(2)-B：半開区間には最小元がないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 最小元が存在すると仮定します。 Lean：`intro he`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最小元と所属と最小性を取り出します。 Lean：`rcases he with ⟨m, hm, hmin⟩`\n3. 後で利用する中間結果を証明する。 半分も同じ集合に属することを示します。 Lean：`have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm`\n4. 後で利用する中間結果を証明する。 最小性を半分の値に適用します。 Lean：`have hle : m ≤ m / 2 := hmin (m / 2) hhalf`\n5. 定義上等しい具体的な式に読み替える。 元の値は正です。 Lean：`change 0 < m ∧ m ≤ 1 at hm`\n6. 線形の等式・不等式から結論を導く。 正の値が自分の半分以下になることはありません。 Lean：`linarith [hm.1]`"

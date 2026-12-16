import Game.Topics.Maps

World "Maps"
Level 28
Title "演習13.5-A：元の写像の像"

Introduction "f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。"

/-- 演習13.5-A：元の写像の像。表示された命題を証明してください。 -/
Statement : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y`。変数名は画面に合わせてください。"
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint "両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "像に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "入力を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。"
  Hint (hidden := true) "入力例：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`。変数名は画面に合わせてください。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "等式と非負性から y ≥ -1 を示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "逆方向では y ≥ -1 を仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hnonneg : 0 ≤ y + 1 := by linarith` で、平方根の中身が非負であることを示します。"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "平方根を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨Real.sqrt (y + 1), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Real.sqrt (y + 1), ?_⟩
  Hint "平方根の二乗を y+1 に書き換えます。"
  Hint (hidden := true) "入力例：`rw [Real.sq_sqrt hnonneg]`。変数名は画面に合わせてください。"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.mapCompId
NewDefinition TextII.shiftedSquare

Conclusion "像は −1 以上の実数全体です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y`\n4. 結論を構成する条件を個別に示す。 両方向を証明します。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 像に属すると仮定します。 Lean：`intro hy`\n6. 仮定を分解し、必要な証人や条件を取り出す。 入力を取り出します。 Lean：`rcases hy with ⟨x, hx⟩`\n7. 後で利用する中間結果を証明する。 平方の非負性を用意します。 Lean：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`\n8. 線形の等式・不等式から結論を導く。 等式と非負性から y ≥ -1 を示します。 Lean：`linarith`\n9. 仮定を置くか、任意の対象を固定する。 逆方向では y ≥ -1 を仮定します。 Lean：`intro hy`\n10. 後で利用する中間結果を証明する。 Lean：`have hnonneg : 0 ≤ y + 1 := by linarith`\n11. 現在のゴールに対応する証明操作を行う。 平方根を証人にします。 Lean：`refine ⟨Real.sqrt (y + 1), ?_⟩`\n12. 等式または同値を用いて書き換える。 平方根の二乗を y+1 に書き換えます。 Lean：`rw [Real.sq_sqrt hnonneg]`\n13. 環の演算規則で多項式の等式を確認する。 残りの等式を示します。 Lean：`ring`"

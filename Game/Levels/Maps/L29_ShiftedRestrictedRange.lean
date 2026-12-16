import Game.Topics.Maps

World "Maps"
Level 29
Title "演習13.5-B：制限した写像の像"

Introduction "定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。"

/-- 演習13.5-B：制限した写像の像。表示された命題を証明してください。 -/
Statement : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "所属を存在命題に展開します。"
  Hint (hidden := true) "入力例：`change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y`。変数名は画面に合わせてください。"
  change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint "両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "像に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "部分型の入力 x を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。"
  Hint (hidden := true) "入力例：`have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val`。変数名は画面に合わせてください。"
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  Hint "等式と非負性を組み合わせます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "逆方向の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hnonneg : 0 ≤ y + 1 := by linarith` で、逆方向の仮定から平方根の中身の非負性を得ます。"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "非負性を持つ部分型の値を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型の値を展開します。"
  Hint (hidden := true) "入力例：`change (Real.sqrt (y + 1)) ^ 2 - 1 = y`。変数名は画面に合わせてください。"
  change (Real.sqrt (y + 1)) ^ 2 - 1 = y
  Hint "平方根の二乗を書き換えます。"
  Hint (hidden := true) "入力例：`rw [Real.sq_sqrt hnonneg]`。変数名は画面に合わせてください。"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem Real.sqrt_nonneg TextII.shiftedRange
NewDefinition TextII.shiftedRestricted

Conclusion "制限前と同じ像です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 所属を存在命題に展開します。 Lean：`change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y`\n4. 結論を構成する条件を個別に示す。 両方向を証明します。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 像に属すると仮定します。 Lean：`intro hy`\n6. 仮定を分解し、必要な証人や条件を取り出す。 部分型の入力 x を取り出します。 Lean：`rcases hy with ⟨x, hx⟩`\n7. 後で利用する中間結果を証明する。 平方の非負性を用意します。 Lean：`have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val`\n8. 線形の等式・不等式から結論を導く。 等式と非負性を組み合わせます。 Lean：`linarith`\n9. 仮定を置くか、任意の対象を固定する。 逆方向の仮定を取ります。 Lean：`intro hy`\n10. 後で利用する中間結果を証明する。 Lean：`have hnonneg : 0 ≤ y + 1 := by linarith`\n11. 現在のゴールに対応する証明操作を行う。 非負性を持つ部分型の値を証人にします。 Lean：`refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩`\n12. 定義上等しい具体的な式に読み替える。 部分型の値を展開します。 Lean：`change (Real.sqrt (y + 1)) ^ 2 - 1 = y`\n13. 等式または同値を用いて書き換える。 平方根の二乗を書き換えます。 Lean：`rw [Real.sq_sqrt hnonneg]`\n14. 環の演算規則で多項式の等式を確認する。 残りの等式を示します。 Lean：`ring`"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 63
Title "発展：有理数には上限が存在しない"

Introduction "平方が2の有理数はないという既習の結果は hNoSquare として明示します。実数の存在や平方根は使用しません。"

/-- 発展：有理数には上限が存在しない。 -/
Statement (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  Hint "上限が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "上限とその性質を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨s, hs⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨s, hs⟩
  Hint (strict := true) "1は切断に属します。"
  Hint (hidden := true) "入力例：`have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num`。変数名は画面に合わせてください。"
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  Hint (strict := true) "上限は上界なので1以上です。"
  Hint (hidden := true) "入力例：`have hle : (1 : ℚ) ≤ s := hs.1 h1`。変数名は画面に合わせてください。"
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  Hint (strict := true) "したがって正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < s := by linarith`。変数名は画面に合わせてください。"
  have hp : 0 < s := by linarith
  Hint (strict := true) "平方が2未満かどうかで分けます。"
  Hint (hidden := true) "入力例：`by_cases hlt : s ^ 2 < 2`。変数名は画面に合わせてください。"
  by_cases hlt : s ^ 2 < 2
  Hint (strict := true) "第一の場合は上限より大きい切断の元が得られます。"
  Hint (hidden := true) "入力例：`have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)`。変数名は画面に合わせてください。"
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  Hint "上界の条件に矛盾します。"
  Hint (hidden := true) "入力例：`exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)`。変数名は画面に合わせてください。"
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  Hint (strict := true) "平方が2と等しい場合は仮定で除外されます。"
  Hint (hidden := true) "入力例：`have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))`。変数名は画面に合わせてください。"
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  Hint "更新式の三つの性質を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩`。変数名は画面に合わせてください。"
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  Hint (strict := true) "更新式も上界です。"
  Hint (hidden := true) "入力例：`have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'`。変数名は画面に合わせてください。"
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  Hint "上限は全ての上界以下であることに矛盾します。"
  Hint (hidden := true) "入力例：`exact (not_lt_of_ge (hs.2 hub)) hlt'`。変数名は画面に合わせてください。"
  exact (not_lt_of_ge (hs.2 hub)) hlt'

NewDefinition IsLUB
NewTheorem TextII.sqrtStepAbove

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 上限が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 上限とその性質を取り出します。 Lean：`rcases h with ⟨s, hs⟩`\n3. 後で利用する中間結果を証明する。 1は切断に属します。 Lean：`have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num`\n4. 後で利用する中間結果を証明する。 上限は上界なので1以上です。 Lean：`have hle : (1 : ℚ) ≤ s := hs.1 h1`\n5. 後で利用する中間結果を証明する。 したがって正です。 Lean：`have hp : 0 < s := by linarith`\n6. 命題の真偽で場合分けする。 平方が2未満かどうかで分けます。 Lean：`by_cases hlt : s ^ 2 < 2`\n7. 後で利用する中間結果を証明する。 第一の場合は上限より大きい切断の元が得られます。 Lean：`have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)`\n8. 得られた証明を現在の結論に適用する。 上界の条件に矛盾します。 Lean：`exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)`\n9. 後で利用する中間結果を証明する。 平方が2と等しい場合は仮定で除外されます。 Lean：`have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))`\n10. 仮定を分解し、必要な証人や条件を取り出す。 更新式の三つの性質を得ます。 Lean：`rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩`\n11. 後で利用する中間結果を証明する。 更新式も上界です。 Lean：`have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'`\n12. 得られた証明を現在の結論に適用する。 上限は全ての上界以下であることに矛盾します。 Lean：`exact (not_lt_of_ge (hs.2 hub)) hlt'`"

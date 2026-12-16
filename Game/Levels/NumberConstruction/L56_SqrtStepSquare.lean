import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 56
Title "発展：更新式の平方"

Introduction "発展：更新式の平方。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：更新式の平方。 -/
Statement (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  Hint (strict := true) "分母は非零です。"
  Hint (hidden := true) "入力例：`have hd : q + 2 ≠ 0 := by linarith`。変数名は画面に合わせてください。"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "更新式を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.sqrtStep`。変数名は画面に合わせてください。"
  unfold TextII.sqrtStep
  Hint "分母を払って等式を整理します。"
  Hint (hidden := true) "入力例：`field_simp [hd] <;> ring`。変数名は画面に合わせてください。"
  field_simp [hd] <;> ring

NewTheorem TextII.sqrtStepDiff

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 分母は非零です。 Lean：`have hd : q + 2 ≠ 0 := by linarith`\n2. 定義を展開する。 更新式を展開します。 Lean：`unfold TextII.sqrtStep`\n3. 現在のゴールに対応する証明操作を行う。 分母を払って等式を整理します。 Lean：`field_simp [hd] <;> ring`"

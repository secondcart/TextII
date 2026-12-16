import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 55
Title "発展：更新式と元の差"

Introduction "field_simp は分母を払うタクティクです。非零分母を確認してから ring で整理します。"

/-- 発展：更新式と元の差。 -/
Statement (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  Hint (strict := true) "分母が非零です。"
  Hint (hidden := true) "入力例：`have hd : q + 2 ≠ 0 := by linarith`。変数名は画面に合わせてください。"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "更新式を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.sqrtStep`。変数名は画面に合わせてください。"
  unfold TextII.sqrtStep
  Hint "分母を払って多項式の等式にします。"
  Hint (hidden := true) "入力例：`field_simp [hd] <;> ring`。変数名は画面に合わせてください。"
  field_simp [hd] <;> ring

NewTactic «field_simp»
NewDefinition TextII.sqrtStep
NewTheorem TextII.sqrtCutDownward

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 分母が非零です。 Lean：`have hd : q + 2 ≠ 0 := by linarith`\n2. 定義を展開する。 更新式を展開します。 Lean：`unfold TextII.sqrtStep`\n3. 現在のゴールに対応する証明操作を行う。 分母を払って多項式の等式にします。 Lean：`field_simp [hd] <;> ring`"

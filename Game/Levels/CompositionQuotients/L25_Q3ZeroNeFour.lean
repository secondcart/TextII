import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 25
Title "反例の準備：法3で0と4は異なる"

Introduction "法3では 0 - 4 が3の倍数ではありません。"

/-- 反例の準備：法3で0と4は異なる。 -/
Statement : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  Hint "商型の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro heq`。変数名は画面に合わせてください。"
  intro heq
  Hint (strict := true) "Quotient.exact で合同関係を取り出します。"
  Hint (hidden := true) "入力例：`have hr : TextII.modRel 3 0 4 := Quotient.exact heq`。変数名は画面に合わせてください。"
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  Hint "整数の証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases hr with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hr with ⟨k, hk⟩
  Hint "整数の一次等式が不可能であることを omega で示します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.q4ZeroEqFour

Conclusion "法4と法3では代表元の同一視が異なります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 商型の等号を仮定します。 Lean：`intro heq`\n2. 後で利用する中間結果を証明する。 Quotient.exact で合同関係を取り出します。 Lean：`have hr : TextII.modRel 3 0 4 := Quotient.exact heq`\n3. 仮定を分解し、必要な証人や条件を取り出す。 整数の証人を取り出します。 Lean：`rcases hr with ⟨k, hk⟩`\n4. 整数・自然数の線形算術を確認する。 整数の一次等式が不可能であることを omega で示します。 Lean：`omega`"

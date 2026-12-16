import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 20
Title "例16.5：法4の合同なら法2の合同"

Introduction "差が 4k なら 2(2k) と書けます。"

/-- 例16.5：法4の合同なら法2の合同。 -/
Statement (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  Hint "法4の合同の証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨k, hk⟩
  Hint "法2の合同を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.modRel`。変数名は画面に合わせてください。"
  unfold TextII.modRel
  Hint "証人 2 * k を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨2 * k, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨2 * k, ?_⟩
  Hint "差を hk で書き換えます。"
  Hint (hidden := true) "入力例：`rw [hk]`。変数名は画面に合わせてください。"
  rw [hk]
  Hint "積の等式を証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "代表元によらないことの根拠です。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 法4の合同の証人を取り出します。 Lean：`rcases h with ⟨k, hk⟩`\n2. 定義を展開する。 法2の合同を展開します。 Lean：`unfold TextII.modRel`\n3. 現在のゴールに対応する証明操作を行う。 証人 2 * k を選びます。 Lean：`refine ⟨2 * k, ?_⟩`\n4. 等式または同値を用いて書き換える。 差を hk で書き換えます。 Lean：`rw [hk]`\n5. 環の演算規則で多項式の等式を確認する。 積の等式を証明します。 Lean：`ring`"

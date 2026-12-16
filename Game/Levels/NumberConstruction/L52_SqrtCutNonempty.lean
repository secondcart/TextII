import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 52
Title "平方根の切断：非空"

Introduction "平方根の切断：非空。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断：非空。 -/
Statement : TextII.sqrtCut.Nonempty := by
  Hint "0を元として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2`。変数名は画面に合わせてください。"
  change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2
  Hint "第一の条件で十分です。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "0以下です。"
  Hint (hidden := true) "入力例：`exact le_refl 0`。変数名は画面に合わせてください。"
  exact le_refl 0

NewDefinition TextII.sqrtCut
NewTheorem TextII.closedRayNotCut

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 0を元として選びます。 Lean：`refine ⟨0, ?_⟩`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2`\n3. 選言の左側を示す。 第一の条件で十分です。 Lean：`left`\n4. 得られた証明を現在の結論に適用する。 0以下です。 Lean：`exact le_refl 0`"

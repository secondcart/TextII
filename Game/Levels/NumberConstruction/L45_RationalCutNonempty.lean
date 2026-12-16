import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 45
Title "有理数の切断：非空"

Introduction "有理数の切断：非空。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：非空。 -/
Statement (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  Hint "境目より1小さい元を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨r - 1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨r - 1, ?_⟩
  Hint "所属を不等式にします。"
  Hint (hidden := true) "入力例：`change r - 1 < r`。変数名は画面に合わせてください。"
  change r - 1 < r
  Hint "不等式を証明します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewDefinition TextII.rationalCut
NewTheorem TextII.constNotRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 境目より1小さい元を選びます。 Lean：`refine ⟨r - 1, ?_⟩`\n2. 定義上等しい具体的な式に読み替える。 所属を不等式にします。 Lean：`change r - 1 < r`\n3. 線形の等式・不等式から結論を導く。 不等式を証明します。 Lean：`linarith`"

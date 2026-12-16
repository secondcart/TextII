import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 13
Title "代表元の乗法は可換"

Introduction "代表元の乗法は可換。定義と既習の定理を一つずつ使いましょう。"

/-- 代表元の乗法は可換。 -/
Statement (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  Hint "順序対の各成分を比較します。"
  Hint (hidden := true) "入力例：`apply Prod.ext`。変数名は画面に合わせてください。"
  apply Prod.ext
  Hint "第一成分を展開します。"
  Hint (hidden := true) "入力例：`change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2`。変数名は画面に合わせてください。"
  change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2
  Hint "交換法則で整理します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring
  Hint "第二成分も展開します。"
  Hint (hidden := true) "入力例：`change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1`。変数名は画面に合わせてください。"
  change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1
  Hint "交換法則で整理します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.intMulLeft Prod.ext

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 順序対の各成分を比較します。 Lean：`apply Prod.ext`\n2. 定義上等しい具体的な式に読み替える。 第一成分を展開します。 Lean：`change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2`\n3. 環の演算規則で多項式の等式を確認する。 交換法則で整理します。 Lean：`ring`\n4. 定義上等しい具体的な式に読み替える。 第二成分も展開します。 Lean：`change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1`\n5. 環の演算規則で多項式の等式を確認する。 交換法則で整理します。 Lean：`ring`"

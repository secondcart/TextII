import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 19
Title "有理数の関係：反射性"

Introduction "有理数の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の関係：反射性。 -/
Statement (p : TextII.RatPair) : TextII.ratRel p p := by
  Hint "交差積の等式に変換します。"
  Hint (hidden := true) "入力例：`change p.1 * p.2.val = p.2.val * p.1`。変数名は画面に合わせてください。"
  change p.1 * p.2.val = p.2.val * p.1
  Hint "乗法の交換法則です。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewDefinition TextII.ratRel
NewTheorem TextII.fracDen

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 交差積の等式に変換します。 Lean：`change p.1 * p.2.val = p.2.val * p.1`\n2. 環の演算規則で多項式の等式を確認する。 乗法の交換法則です。 Lean：`ring`"

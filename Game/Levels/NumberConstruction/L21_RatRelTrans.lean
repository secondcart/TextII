import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 21
Title "有理数の関係：非零分母による消去"

Introduction "有理数の関係：非零分母による消去。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の関係：非零分母による消去。 -/
Statement (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  Hint "第一の交差積です。"
  Hint (hidden := true) "入力例：`change p.1 * q.2.val = p.2.val * q.1 at hp`。変数名は画面に合わせてください。"
  change p.1 * q.2.val = p.2.val * q.1 at hp
  Hint "第二の交差積です。"
  Hint (hidden := true) "入力例：`change q.1 * r.2.val = q.2.val * r.1 at hq`。変数名は画面に合わせてください。"
  change q.1 * r.2.val = q.2.val * r.1 at hq
  Hint "示すべき等式を明示します。"
  Hint (hidden := true) "入力例：`change p.1 * r.2.val = p.2.val * r.1`。変数名は画面に合わせてください。"
  change p.1 * r.2.val = p.2.val * r.1
  Hint "中間の分母は非零です。右から掛けた等式に帰着させます。"
  Hint (hidden := true) "入力例：`apply mul_right_cancel₀ q.2.property`。変数名は画面に合わせてください。"
  apply mul_right_cancel₀ q.2.property
  Hint "第一の等式に r の分母、第二の等式に p の分母を掛けて加えます。"
  Hint (hidden := true) "入力例：`linear_combination r.2.val * hp + p.2.val * hq`。変数名は画面に合わせてください。"
  linear_combination r.2.val * hp + p.2.val * hq

NewTheorem TextII.ratRelSymm mul_right_cancel₀

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 第一の交差積です。 Lean：`change p.1 * q.2.val = p.2.val * q.1 at hp`\n2. 定義上等しい具体的な式に読み替える。 第二の交差積です。 Lean：`change q.1 * r.2.val = q.2.val * r.1 at hq`\n3. 定義上等しい具体的な式に読み替える。 示すべき等式を明示します。 Lean：`change p.1 * r.2.val = p.2.val * r.1`\n4. 結論を導く定理の前提を新たな目標とする。 中間の分母は非零です。右から掛けた等式に帰着させます。 Lean：`apply mul_right_cancel₀ q.2.property`\n5. 現在のゴールに対応する証明操作を行う。 第一の等式に r の分母、第二の等式に p の分母を掛けて加えます。 Lean：`linear_combination r.2.val * hp + p.2.val * hq`"

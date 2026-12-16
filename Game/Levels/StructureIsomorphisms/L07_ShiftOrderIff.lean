import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 7
Title "順序の保存と反映"

Introduction "順序の保存と反映。定義と既習の定理を一つずつ使いましょう。"

/-- 順序の保存と反映。 -/
Statement (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  Hint "順序同型には両方向の含意が必要です。"
  Hint (hidden := true) "入力例：`change x + 1 ≤ y + 1 ↔ x ≤ y`。変数名は画面に合わせてください。"
  change x + 1 ≤ y + 1 ↔ x ≤ y
  Hint "整数の順序を利用します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.shiftMonotone

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 順序同型には両方向の含意が必要です。 Lean：`change x + 1 ≤ y + 1 ↔ x ≤ y`\n2. 整数・自然数の線形算術を確認する。 整数の順序を利用します。 Lean：`omega`"

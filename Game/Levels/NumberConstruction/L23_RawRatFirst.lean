import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 23
Title "反例の準備：第一の関係"

Introduction "反例の準備：第一の関係。定義と既習の定理を一つずつ使いましょう。"

/-- 反例の準備：第一の関係。 -/
Statement : TextII.rawRatRel (1, 1) (0, 0) := by
  Hint "交差積を計算します。"
  Hint (hidden := true) "入力例：`change (1 : ℤ) * 0 = 1 * 0`。変数名は画面に合わせてください。"
  change (1 : ℤ) * 0 = 1 * 0
  Hint "両辺は0です。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.rawRatRel
NewTheorem TextII.halfEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 交差積を計算します。 Lean：`change (1 : ℤ) * 0 = 1 * 0`\n2. 具体的な数値を計算する。 両辺は0です。 Lean：`norm_num`"

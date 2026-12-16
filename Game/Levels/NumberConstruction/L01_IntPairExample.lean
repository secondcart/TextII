import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 1
Title "形式的な差の同値性"

Introduction "形式的な差の同値性。定義と既習の定理を一つずつ使いましょう。"

/-- 形式的な差の同値性。 -/
Statement : TextII.intRel (3, 1) (5, 3) := by
  Hint "同値関係を自然数の等式に直します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff]`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff]
  Hint "両辺を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.intRel
NewTheorem TextII.intRel_iff

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 同値の補題で関係を等式に書き換える。 同値関係を自然数の等式に直します。 Lean：`rw [TextII.intRel_iff]`\n2. 具体的な数値を計算する。 両辺を計算します。 Lean：`norm_num`"

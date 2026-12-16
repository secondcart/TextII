import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 53
Title "平方根の切断：真部分集合"

Introduction "平方根の切断：真部分集合。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断：真部分集合。 -/
Statement : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  Hint "2は切断に属しません。"
  Hint (hidden := true) "入力例：`refine ⟨2, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨2, ?_⟩
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)`。変数名は画面に合わせてください。"
  change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)
  Hint "どちらも偽です。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.sqrtCutNonempty

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 2は切断に属しません。 Lean：`refine ⟨2, ?_⟩`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)`\n3. 具体的な数値を計算する。 どちらも偽です。 Lean：`norm_num`"

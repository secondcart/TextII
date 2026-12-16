import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 47
Title "有理数の切断：下方閉性"

Introduction "有理数の切断：下方閉性。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：下方閉性。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  Hint "二つの元と仮定を取ります。"
  Hint (hidden := true) "入力例：`intro x hx y hy`。変数名は画面に合わせてください。"
  intro x hx y hy
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change x < r at hx`。変数名は画面に合わせてください。"
  change x < r at hx
  Hint "目標の所属を展開します。"
  Hint (hidden := true) "入力例：`change y < r`。変数名は画面に合わせてください。"
  change y < r
  Hint "不等式の推移性です。"
  Hint (hidden := true) "入力例：`exact lt_trans hy hx`。変数名は画面に合わせてください。"
  exact lt_trans hy hx

NewTheorem TextII.rationalCutProper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの元と仮定を取ります。 Lean：`intro x hx y hy`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change x < r at hx`\n3. 定義上等しい具体的な式に読み替える。 目標の所属を展開します。 Lean：`change y < r`\n4. 得られた証明を現在の結論に適用する。 不等式の推移性です。 Lean：`exact lt_trans hy hx`"

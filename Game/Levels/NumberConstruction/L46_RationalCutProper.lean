import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 46
Title "有理数の切断：全体ではない"

Introduction "有理数の切断：全体ではない。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：全体ではない。 -/
Statement (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  Hint "境目自身を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨r, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨r, ?_⟩
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change ¬ r < r`。変数名は画面に合わせてください。"
  change ¬ r < r
  Hint "厳密な不等式は反射的ではありません。"
  Hint (hidden := true) "入力例：`exact lt_irrefl r`。変数名は画面に合わせてください。"
  exact lt_irrefl r

NewTheorem TextII.rationalCutNonempty

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 境目自身を選びます。 Lean：`refine ⟨r, ?_⟩`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change ¬ r < r`\n3. 得られた証明を現在の結論に適用する。 厳密な不等式は反射的ではありません。 Lean：`exact lt_irrefl r`"

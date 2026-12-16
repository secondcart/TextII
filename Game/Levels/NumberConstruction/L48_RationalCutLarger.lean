import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 48
Title "有理数の切断：さらに大きい元"

Introduction "有理数の切断：さらに大きい元。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：さらに大きい元。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  Hint "任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "境目より小さいことを展開します。"
  Hint (hidden := true) "入力例：`change x < r at hx`。変数名は画面に合わせてください。"
  change x < r at hx
  Hint "境目との中点を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(x + r) / 2, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(x + r) / 2, ?_, ?_⟩
  Hint "中点の所属を展開します。"
  Hint (hidden := true) "入力例：`change (x + r) / 2 < r`。変数名は画面に合わせてください。"
  change (x + r) / 2 < r
  Hint "中点は境目より小さいです。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "中点は x より大きいです。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.rationalCutDownward

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の元を取ります。 Lean：`intro x hx`\n2. 定義上等しい具体的な式に読み替える。 境目より小さいことを展開します。 Lean：`change x < r at hx`\n3. 現在のゴールに対応する証明操作を行う。 境目との中点を選びます。 Lean：`refine ⟨(x + r) / 2, ?_, ?_⟩`\n4. 定義上等しい具体的な式に読み替える。 中点の所属を展開します。 Lean：`change (x + r) / 2 < r`\n5. 線形の等式・不等式から結論を導く。 中点は境目より小さいです。 Lean：`linarith`\n6. 線形の等式・不等式から結論を導く。 中点は x より大きいです。 Lean：`linarith`"

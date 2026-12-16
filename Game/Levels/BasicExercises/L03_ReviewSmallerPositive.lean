import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 3
Title "演習28.2(2)：より小さい正の実数の存在"

Introduction "存在する実数が正であるという条件も必要です。量化記号への翻訳を確認した後、証明に進みます。"

/-- 演習28.2(2)：より小さい正の実数の存在。 -/
Statement : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  Hint "正の実数を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "二つの不等式を満たす証人を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨ε / 2, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨ε / 2, ?_, ?_⟩
  Hint "選んだ元が正であることを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "元の正数より小さいことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.reviewRealNoMaximum

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 正の実数を取ります。 Lean：`intro ε hε`\n2. 現在のゴールに対応する証明操作を行う。 二つの不等式を満たす証人を選びます。 Lean：`refine ⟨ε / 2, ?_, ?_⟩`\n3. 線形の等式・不等式から結論を導く。 選んだ元が正であることを示します。 Lean：`linarith`\n4. 線形の等式・不等式から結論を導く。 元の正数より小さいことを示します。 Lean：`linarith`"

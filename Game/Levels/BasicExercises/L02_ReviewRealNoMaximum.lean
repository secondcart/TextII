import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 2
Title "演習28.2(1)：実数には最大元がない"

Introduction "記述式の翻訳は ∀ x : ℝ, ∃ y : ℝ, x < y です。証明は補充演習です。"

/-- 演習28.2(1)：実数には最大元がない。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  Hint "任意の実数を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "それより大きい実数を具体的に選びます。"
  Hint (hidden := true) "入力例：`use x + 1`。変数名は画面に合わせてください。"
  use x + 1
  Hint "選んだ値が条件を満たすことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.reviewInterDiff

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の実数を取ります。 Lean：`intro x`\n2. 存在を示すための具体的な証人を選ぶ。 それより大きい実数を具体的に選びます。 Lean：`use x + 1`\n3. 線形の等式・不等式から結論を導く。 選んだ値が条件を満たすことを示します。 Lean：`linarith`"

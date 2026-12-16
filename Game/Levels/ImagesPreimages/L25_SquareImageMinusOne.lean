import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 25
Title "反例の準備：-1 の像に 1 が属する"

Introduction "例15.3の反例を作るための最初の所属証明です。"

/-- 反例の準備：-1 の像に 1 が属する。 -/
Statement : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  Hint "証人として -1 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨-1, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-1, ?_, ?_⟩
  Hint "-1 は -1 だけの一点集合に属します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "平方写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change (-1 : ℝ) ^ 2 = 1`。変数名は画面に合わせてください。"
  change (-1 : ℝ) ^ 2 = 1
  Hint "平方を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num


Conclusion "-1 は出力 1 を与えます。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 証人として -1 を選びます。 Lean：`refine ⟨-1, ?_, ?_⟩`\n2. 両辺が定義上等しいことを確認する。 -1 は -1 だけの一点集合に属します。 Lean：`rfl`\n3. 定義上等しい具体的な式に読み替える。 平方写像の定義を展開します。 Lean：`change (-1 : ℝ) ^ 2 = 1`\n4. 具体的な数値を計算する。 平方を計算します。 Lean：`norm_num`"

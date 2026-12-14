import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 25
Title "反例の準備：-1 の像に 1 が属する"

Introduction "例15.3の反例を作るための最初の所属証明です。"

/-- 反例の準備：-1 の像に 1 が属する。 -/
Statement : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  Hint "証人として -1 を選びます。"
  refine ⟨-1, ?_, ?_⟩
  Hint "-1 は -1 だけの一点集合に属します。"
  rfl
  Hint "平方写像の定義を展開します。"
  change (-1 : ℝ) ^ 2 = 1
  Hint "平方を計算します。"
  norm_num


Conclusion "-1 は出力 1 を与えます。"

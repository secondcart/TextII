import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 25
Title "反例の準備：-1 の像に 1 が属する"

Introduction "
1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

共通部分の像の反例を作るための最初の所属証明です。
"

/-- 反例の準備：-1 の像に 1 が属する。 -/
Statement : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  Hint (strict := true) "証人として -1 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-1, ?_, ?_⟩`"
  refine ⟨-1, ?_, ?_⟩
  Hint (strict := true) "-1 は -1 だけの一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "平方写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (-1 : ℝ) ^ 2 = 1`"
  change (-1 : ℝ) ^ 2 = 1
  Hint (strict := true) "平方を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
−1 の平方は 1 です。負の数だけからなる一点集合の像にも、正の数 1 が現れます。
"

import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 25
Title "負の一点集合の像への所属"

Introduction "
単射性を外した場合を平方写像で調べます。まず負の数だけを含む一点集合に注目します。指定された出力を生む入力は、その集合の中にありますか。
"

/-- 負の一点集合の像への所属。 -/
Statement : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  Hint "この一点集合の中で、指定された値に届く入力の候補は何ですか。"
  Hint (hidden := true) "入力例　`refine ⟨-1, ?_, ?_⟩`"
  refine ⟨-1, ?_, ?_⟩
  Hint "-1 は -1 だけの一点集合に属します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "平方写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change (-1 : ℝ) ^ 2 = 1`"
  change (-1 : ℝ) ^ 2 = 1
  Hint "平方を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
−1 の平方は 1 です。負の数だけからなる一点集合の像にも、正の数 1 が現れます。
"

import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 26
Title "正の一点集合の像への所属"

Introduction "
第25問と同じ出力に、別の一点集合からも届くでしょうか。今度は正の数だけを含む集合で確かめましょう。
"

/-- 正の一点集合の像への所属。 -/
Statement : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  Hint "今回の一点集合から取れる入力は何でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨1, ?_, ?_⟩`"
  refine ⟨1, ?_, ?_⟩
  Hint "1 は 1 だけの一点集合に属します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "平方写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change (1 : ℝ) ^ 2 = 1`"
  change (1 : ℝ) ^ 2 = 1
  Hint "平方を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
1 の平方も 1 です。二つの一点集合は交わりませんが、それぞれの像には共通の元 1 ができました。
"

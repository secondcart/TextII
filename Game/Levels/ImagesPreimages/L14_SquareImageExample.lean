import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 14
Title "区間 [-2,1] の像"

Introduction "
[−2, 1] の左端と右端の二乗を比べましょう。最小値は端点で取るでしょうか。予想を立ててから、第13問の定理を具体的な区間に適用してください。
"

/-- 区間 [-2,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  Hint (strict := true) "第13問の `TextII.squareImageInterval` に r = 2、s = 1 を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)`"
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  Hint "数値の二乗を計算します。"
  Hint (hidden := true) "入力例　`norm_num at {h}`"
  norm_num at h
  Hint "得られた集合の等号を使います。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.squareImageInterval

Conclusion "
### 紙の証明
区間内で絶対値は 2 以下なので平方は 0 以上 4 以下です。逆に 0 ≤ y ≤ 4 に対して −√y は −2 以上 0 以下で、その平方は y です。よって像は [0, 4] です。Lean の証明では第13問を通じて排中律を使いました。
"

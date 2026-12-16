import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 14
Title "例15.1：区間 [-2,1] の像"

Introduction "例15.1の像を、前問の負の平方根を用いた一般定理から求めます。"

/-- 例15.1：区間 [-2,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  Hint (strict := true) "前問の一般定理に r=2、s=1 を代入します。"
  Hint (hidden := true) "入力例：`have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)`。変数名は画面に合わせてください。"
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  Hint "数値の二乗を計算します。"
  Hint (hidden := true) "入力例：`norm_num at h`。変数名は画面に合わせてください。"
  norm_num at h
  Hint "得られた集合の等号を使います。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.squareImageInterval

Conclusion "像は閉区間 [0,4] です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 前問の一般定理に r=2、s=1 を代入します。 Lean：`have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)`\n2. 具体的な数値を計算する。 数値の二乗を計算します。 Lean：`norm_num at h`\n3. 得られた証明を現在の結論に適用する。 得られた集合の等号を使います。 Lean：`exact h`"

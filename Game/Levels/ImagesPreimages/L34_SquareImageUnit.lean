import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 34
Title "演習15.5-C：区間 [-1,1] の像"

Introduction "例15.1で負の平方根を選んだ証明を再利用します。"

/-- 演習15.5-C：区間 [-1,1] の像。 -/
Statement : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  Hint (strict := true) "区間の像の一般定理に r=1、s=1 を代入します。"
  Hint (hidden := true) "入力例：`have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)`。変数名は画面に合わせてください。"
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  Hint "1 の二乗を計算します。"
  Hint (hidden := true) "入力例：`norm_num at h`。変数名は画面に合わせてください。"
  norm_num at h
  Hint "得られた集合の等号を使います。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h


Conclusion "逆像の像を求める準備ができました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 区間の像の一般定理に r=1、s=1 を代入します。 Lean：`have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)`\n2. 具体的な数値を計算する。 1 の二乗を計算します。 Lean：`norm_num at h`\n3. 得られた証明を現在の結論に適用する。 得られた集合の等号を使います。 Lean：`exact h`"

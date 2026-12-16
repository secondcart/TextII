import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 11
Title "準備：半径2の上界"

Introduction "例15.1で使う具体的な補助定理を準備します。"

/-- 準備：半径2の上界。 -/
Statement (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  Hint (strict := true) "一般定理に r=2 を代入します。2 の非負性は norm_num で証明します。"
  Hint (hidden := true) "入力例：`have h := TextII.sqLeBound x 2 (by norm_num)`。変数名は画面に合わせてください。"
  have h := TextII.sqLeBound x 2 (by norm_num)
  Hint "2 の二乗を 4 に計算します。"
  Hint (hidden := true) "入力例：`norm_num at h`。変数名は画面に合わせてください。"
  norm_num at h
  Hint "得られた同値関係が目標です。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.boundLeSq

Conclusion "抽象的な定理を具体的な数値に適用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 一般定理に r=2 を代入します。2 の非負性は norm_num で証明します。 Lean：`have h := TextII.sqLeBound x 2 (by norm_num)`\n2. 具体的な数値を計算する。 2 の二乗を 4 に計算します。 Lean：`norm_num at h`\n3. 得られた証明を現在の結論に適用する。 得られた同値関係が目標です。 Lean：`exact h`"

import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 8
Title "準備：平方の上界から上側の境界"

Introduction "前問と対になる上側の境界の証明です。"

/-- 準備：平方の上界から上側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  Hint "x ≤ r が成り立たないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "否定から r < x を得ます。"
  Hint (hidden := true) "入力例：`have hlt : r < x := lt_of_not_ge hn`。変数名は画面に合わせてください。"
  have hlt : r < x := lt_of_not_ge hn
  Hint (strict := true) "x-r が正であることを示します。"
  Hint (hidden := true) "入力例：`have h1 : 0 < x - r := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 < x - r := by linarith
  Hint (strict := true) "r の非負性を使って x+r が正と示します。"
  Hint (hidden := true) "入力例：`have h2 : 0 < x + r := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 < x + r := by linarith
  Hint (strict := true) "正の因子の積は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  Hint "x²-r² が正になり、仮定と矛盾します。"
  Hint (hidden := true) "入力例：`nlinarith only [h, hp]`。変数名は画面に合わせてください。"
  nlinarith only [h, hp]


Conclusion "二つの境界がそろいました。\n\n### 証明の流れとLeanの対応\n1. 結論の否定を仮定して矛盾を導く。 x ≤ r が成り立たないと仮定します。 Lean：`by_contra hn`\n2. 後で利用する中間結果を証明する。 否定から r < x を得ます。 Lean：`have hlt : r < x := lt_of_not_ge hn`\n3. 後で利用する中間結果を証明する。 x-r が正であることを示します。 Lean：`have h1 : 0 < x - r := by linarith`\n4. 後で利用する中間結果を証明する。 r の非負性を使って x+r が正と示します。 Lean：`have h2 : 0 < x + r := by linarith`\n5. 後で利用する中間結果を証明する。 正の因子の積は正です。 Lean：`have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2`\n6. 多項式の等式・不等式から結論を導く。 x²-r² が正になり、仮定と矛盾します。 Lean：`nlinarith only [h, hp]`"

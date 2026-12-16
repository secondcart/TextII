import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 7
Title "準備：平方の上界から下側の境界"

Introduction "r が非負のとき、平方の上界から x が -r より小さくないことを示します。"

/-- 準備：平方の上界から下側の境界。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  Hint "-r ≤ x が成り立たないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "不等式の否定から x < -r を得ます。"
  Hint (hidden := true) "入力例：`have hlt : x < -r := lt_of_not_ge hn`。変数名は画面に合わせてください。"
  have hlt : x < -r := lt_of_not_ge hn
  Hint (strict := true) "-r より x が小さいので差は正です。"
  Hint (hidden := true) "入力例：`have h1 : 0 < -r - x := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 < -r - x := by linarith
  Hint (strict := true) "r が非負であることと x < -r を使います。"
  Hint (hidden := true) "入力例：`have h2 : 0 < r - x := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 < r - x := by linarith
  Hint (strict := true) "二つの正の因子の積は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  Hint "積は x²-r² に等しく、平方の上界と矛盾します。"
  Hint (hidden := true) "入力例：`nlinarith only [h, hp]`。変数名は画面に合わせてください。"
  nlinarith only [h, hp]


Conclusion "因数分解して積の符号を調べる証明です。\n\n### 証明の流れとLeanの対応\n1. 結論の否定を仮定して矛盾を導く。 -r ≤ x が成り立たないと仮定します。 Lean：`by_contra hn`\n2. 後で利用する中間結果を証明する。 不等式の否定から x < -r を得ます。 Lean：`have hlt : x < -r := lt_of_not_ge hn`\n3. 後で利用する中間結果を証明する。 -r より x が小さいので差は正です。 Lean：`have h1 : 0 < -r - x := by linarith`\n4. 後で利用する中間結果を証明する。 r が非負であることと x < -r を使います。 Lean：`have h2 : 0 < r - x := by linarith`\n5. 後で利用する中間結果を証明する。 二つの正の因子の積は正です。 Lean：`have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2`\n6. 多項式の等式・不等式から結論を導く。 積は x²-r² に等しく、平方の上界と矛盾します。 Lean：`nlinarith only [h, hp]`"

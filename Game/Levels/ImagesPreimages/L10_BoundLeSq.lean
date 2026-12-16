import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 10
Title "平方の下界と二つの範囲の同値"

Introduction "平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。"

/-- 平方の下界と二つの範囲の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "平方の下界を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "左側の範囲に入るかで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases hl : x ≤ -r`。変数名は画面に合わせてください。"
  by_cases hl : x ≤ -r
  Hint "左側なら選言が成立します。"
  Hint (hidden := true) "入力例：`exact Or.inl hl`。変数名は画面に合わせてください。"
  exact Or.inl hl
  Hint "左側でない場合は右側を証明します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "右側にも入らないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hu`。変数名は画面に合わせてください。"
  by_contra hu
  Hint (strict := true) "左側でないことから -r < x を得ます。"
  Hint (hidden := true) "入力例：`have hl' : -r < x := lt_of_not_ge hl`。変数名は画面に合わせてください。"
  have hl' : -r < x := lt_of_not_ge hl
  Hint (strict := true) "右側でないことから x < r を得ます。"
  Hint (hidden := true) "入力例：`have hu' : x < r := lt_of_not_ge hu`。変数名は画面に合わせてください。"
  have hu' : x < r := lt_of_not_ge hu
  Hint (strict := true) "下側の厳密な不等式から正の因子を得ます。"
  Hint (hidden := true) "入力例：`have h1 : 0 < x + r := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 < x + r := by linarith
  Hint (strict := true) "上側の厳密な不等式から正の因子を得ます。"
  Hint (hidden := true) "入力例：`have h2 : 0 < r - x := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 < r - x := by linarith
  Hint (strict := true) "積は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  Hint "r²-x² が正になり平方の下界と矛盾します。"
  Hint (hidden := true) "入力例：`nlinarith only [h, hp]`。変数名は画面に合わせてください。"
  nlinarith only [h, hp]
  Hint "逆方向：二つの範囲のどちらかに入ると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "選言を二つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases h with hl | hu`。変数名は画面に合わせてください。"
  rcases h with hl | hu
  Hint (strict := true) "左側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h1 : 0 ≤ -r - x := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 ≤ -r - x := by linarith
  Hint (strict := true) "r の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h2 : 0 ≤ r - x := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "積は非負です。"
  Hint (hidden := true) "入力例：`have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  Hint (hidden := true) "入力例：`nlinarith only [hp]`。変数名は画面に合わせてください。"
  nlinarith only [hp]
  Hint (strict := true) "右側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h1 : 0 ≤ x - r := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 ≤ x - r := by linarith
  Hint (strict := true) "r の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h2 : 0 ≤ x + r := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 ≤ x + r := by linarith
  Hint (strict := true) "積は非負です。"
  Hint (hidden := true) "入力例：`have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  Hint (hidden := true) "入力例：`nlinarith only [hp]`。変数名は画面に合わせてください。"
  nlinarith only [hp]

NewTheorem TextII.sqLeBound

Conclusion "平方の上界は区間、下界は二つの範囲を与えます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 平方の下界を仮定します。 Lean：`intro h`\n3. 命題の真偽で場合分けする。 左側の範囲に入るかで場合分けします。 Lean：`by_cases hl : x ≤ -r`\n4. 得られた証明を現在の結論に適用する。 左側なら選言が成立します。 Lean：`exact Or.inl hl`\n5. 選言の右側を示す。 左側でない場合は右側を証明します。 Lean：`right`\n6. 結論の否定を仮定して矛盾を導く。 右側にも入らないと仮定します。 Lean：`by_contra hu`\n7. 後で利用する中間結果を証明する。 左側でないことから -r < x を得ます。 Lean：`have hl' : -r < x := lt_of_not_ge hl`\n8. 後で利用する中間結果を証明する。 右側でないことから x < r を得ます。 Lean：`have hu' : x < r := lt_of_not_ge hu`\n9. 後で利用する中間結果を証明する。 下側の厳密な不等式から正の因子を得ます。 Lean：`have h1 : 0 < x + r := by linarith`\n10. 後で利用する中間結果を証明する。 上側の厳密な不等式から正の因子を得ます。 Lean：`have h2 : 0 < r - x := by linarith`\n11. 後で利用する中間結果を証明する。 積は正です。 Lean：`have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2`\n12. 多項式の等式・不等式から結論を導く。 r²-x² が正になり平方の下界と矛盾します。 Lean：`nlinarith only [h, hp]`\n13. 仮定を置くか、任意の対象を固定する。 逆方向：二つの範囲のどちらかに入ると仮定します。 Lean：`intro h`\n14. 仮定を分解し、必要な証人や条件を取り出す。 選言を二つの場合に分けます。 Lean：`rcases h with hl | hu`\n15. 後で利用する中間結果を証明する。 左側の範囲から最初の因子の非負性を得ます。 Lean：`have h1 : 0 ≤ -r - x := by linarith`\n16. 後で利用する中間結果を証明する。 r の非負性も使って二番目の因子の非負性を得ます。 Lean：`have h2 : 0 ≤ r - x := by linarith`\n17. 後で利用する中間結果を証明する。 積は非負です。 Lean：`have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2`\n18. 多項式の等式・不等式から結論を導く。 x²-r² が非負であることを示します。 Lean：`nlinarith only [hp]`\n19. 後で利用する中間結果を証明する。 右側の範囲から最初の因子の非負性を得ます。 Lean：`have h1 : 0 ≤ x - r := by linarith`\n20. 後で利用する中間結果を証明する。 r の非負性も使って二番目の因子の非負性を得ます。 Lean：`have h2 : 0 ≤ x + r := by linarith`\n21. 後で利用する中間結果を証明する。 積は非負です。 Lean：`have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2`\n22. 多項式の等式・不等式から結論を導く。 x²-r² が非負であることを示します。 Lean：`nlinarith only [hp]`"

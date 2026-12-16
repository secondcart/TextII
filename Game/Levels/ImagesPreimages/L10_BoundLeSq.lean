import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 10
Title "平方の下界と二つの範囲の同値"

Introduction "
平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。
"

/-- 平方の下界と二つの範囲の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  Hint (strict := true) "同値を二方向に分けます。最初は `{r} ^ 2 ≤ {x} ^ 2 → {x} ≤ -{r} ∨ {r} ≤ {x}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "平方の下界を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "左側の範囲に入るかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hl : {x} ≤ -{r}`"
  by_cases hl : x ≤ -r
  Hint (strict := true) "目標は `{x} ≤ -{r} ∨ {r} ≤ {x}` です。左側なら選言が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {hl}`"
  exact Or.inl hl
  Hint (strict := true) "左側でない場合は右側を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "右側にも入らないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hu`"
  by_contra hu
  Hint (strict := true) "左側でないことから -{r} < {x} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hl' : -{r} < {x} := lt_of_not_ge {hl}`"
  have hl' : -r < x := lt_of_not_ge hl
  Hint (strict := true) "右側でないことから {x} < {r} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hu' : {x} < {r} := lt_of_not_ge {hu}`"
  have hu' : x < r := lt_of_not_ge hu
  Hint (strict := true) "下側の厳密な不等式から正の因子を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 < {x} + {r} := by linarith`"
  have h1 : 0 < x + r := by linarith
  Hint (strict := true) "上側の厳密な不等式から正の因子を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 < {r} - {x} := by linarith`"
  have h2 : 0 < r - x := by linarith
  Hint (strict := true) "途中で使う `0 < ({x} + {r}) * ({r} - {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < ({x} + {r}) * ({r} - {x}) := mul_pos {h1} {h2}`"
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  Hint (strict := true) "r²-x² が正になり平方の下界と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{h}, {hp}]`"
  nlinarith only [h, hp]
  Hint (strict := true) "逆方向：二つの範囲のどちらかに入ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "選言を二つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hl | hu`"
  rcases h with hl | hu
  Hint (strict := true) "左側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ -{r} - {x} := by linarith`"
  have h1 : 0 ≤ -r - x := by linarith
  Hint (strict := true) "{r} の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {r} - {x} := by linarith`"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "途中で使う `0 ≤ (-{r} - {x}) * ({r} - {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ (-{r} - {x}) * ({r} - {x}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  Hint (strict := true) "x²-r² が非負であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]
  Hint (strict := true) "右側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ {x} - {r} := by linarith`"
  have h1 : 0 ≤ x - r := by linarith
  Hint (strict := true) "{r} の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {x} + {r} := by linarith`"
  have h2 : 0 ≤ x + r := by linarith
  Hint (strict := true) "途中で使う `0 ≤ ({x} - {r}) * ({x} + {r})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ ({x} - {r}) * ({x} + {r}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  Hint (strict := true) "x²-r² が非負であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]

NewTheorem TextII.sqLeBound

Conclusion "
### 証明を振り返る
x² ≥ r² は、非負の r について原点からの距離が r 以上という条件です。左側と右側の二つの範囲のどちらかに入れば十分です。
"

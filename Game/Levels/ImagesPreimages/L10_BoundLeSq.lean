import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 10
Title "平方の下界と二つの範囲の同値"

Introduction "
第9問の不等号を逆にすると、どの点が残るでしょうか。両端も含むことに注意します。順方向では `by_cases` で左の範囲に入るかを分け、残った場合に `by_contra` を使います。
"

/-- 平方の下界と二つの範囲の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  Hint "同値を二方向に分けます。最初は `{r} ^ 2 ≤ {x} ^ 2 → {x} ≤ -{r} ∨ {r} ≤ {x}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "平方の下界を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "左側の範囲に入るかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hl : {x} ≤ -{r}`"
  by_cases hl : x ≤ -r
  Hint "目標は `{x} ≤ -{r} ∨ {r} ≤ {x}` です。左側なら選言が成立します。"
  Hint (hidden := true) "入力例　`exact Or.inl {hl}`"
  exact Or.inl hl
  Hint "左側でない場合は右側を証明します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "右側にも入らないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hu`"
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
  Hint (strict := true) "両端からの距離がどちらも正です。積が正であることから平方の大小を比べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < ({x} + {r}) * ({r} - {x}) := mul_pos {h1} {h2}`"
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  Hint "r²-x² が正になり平方の下界と矛盾します。"
  Hint (hidden := true) "入力例　`nlinarith only [{h}, {hp}]`"
  nlinarith only [h, hp]
  Hint "逆方向：二つの範囲のどちらかに入ると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "選言を二つの場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with hl | hu`"
  rcases h with hl | hu
  Hint (strict := true) "左側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ -{r} - {x} := by linarith`"
  have h1 : 0 ≤ -r - x := by linarith
  Hint (strict := true) "{r} の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {r} - {x} := by linarith`"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "負の側で得た二つの非負の差を掛けます。展開するとどちらの平方が先に来ますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ (-{r} - {x}) * ({r} - {x}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  Hint (hidden := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]
  Hint (strict := true) "右側の範囲から最初の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ {x} - {r} := by linarith`"
  have h1 : 0 ≤ x - r := by linarith
  Hint (strict := true) "{r} の非負性も使って二番目の因子の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {x} + {r} := by linarith`"
  have h2 : 0 ≤ x + r := by linarith
  Hint (strict := true) "正の側でも、二つの非負の因子を掛けて平方の差を作れます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ ({x} - {r}) * ({x} + {r}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  Hint (hidden := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]

NewTheorem TextII.sqLeBound

Conclusion "
### 証明を振り返る
順方向では `by_cases` と `by_contra` で排中律を使います。−r < x < r なら両端からの距離の積 r² − x² は正となり、仮定に反します。逆方向は与えられた選言を分け、どちらの側でも x² − r² が非負になることを示しました。
"

import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 10
Title "平方の下界と二つの範囲の同値"

Introduction "平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。"

/-- 平方の下界と二つの範囲の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  Hint "同値の二方向を分けます。"
  constructor
  Hint "平方の下界を仮定します。"
  intro h
  Hint "左側の範囲に入るかで場合分けします。"
  by_cases hl : x ≤ -r
  Hint "左側なら選言が成立します。"
  exact Or.inl hl
  Hint "左側でない場合は右側を証明します。"
  right
  Hint "右側にも入らないと仮定します。"
  by_contra hu
  Hint "左側でないことから -r < x を得ます。"
  have hl' : -r < x := lt_of_not_ge hl
  Hint "右側でないことから x < r を得ます。"
  have hu' : x < r := lt_of_not_ge hu
  Hint "下側の厳密な不等式から正の因子を得ます。"
  have h1 : 0 < x + r := by linarith
  Hint "上側の厳密な不等式から正の因子を得ます。"
  have h2 : 0 < r - x := by linarith
  Hint "積は正です。"
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  Hint "r²-x² が正になり平方の下界と矛盾します。"
  nlinarith only [h, hp]
  Hint "逆方向：二つの範囲のどちらかに入ると仮定します。"
  intro h
  Hint "選言を二つの場合に分けます。"
  rcases h with hl | hu
  Hint "左側の範囲から最初の因子の非負性を得ます。"
  have h1 : 0 ≤ -r - x := by linarith
  Hint "r の非負性も使って二番目の因子の非負性を得ます。"
  have h2 : 0 ≤ r - x := by linarith
  Hint "積は非負です。"
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  nlinarith only [hp]
  Hint "右側の範囲から最初の因子の非負性を得ます。"
  have h1 : 0 ≤ x - r := by linarith
  Hint "r の非負性も使って二番目の因子の非負性を得ます。"
  have h2 : 0 ≤ x + r := by linarith
  Hint "積は非負です。"
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  Hint "x²-r² が非負であることを示します。"
  nlinarith only [hp]

NewTheorem TextII.sqLeBound

Conclusion "平方の上界は区間、下界は二つの範囲を与えます。"

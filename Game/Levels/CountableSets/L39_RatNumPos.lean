import Game.Doc.Support
import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 39
Title "正の有理数の分子は正"

Introduction "
正の有理数 r を既約分数で書いたとき、分子の符号を分母からどう判断できますか。`r.val.num` は整数、`r.val.den` は正の自然数です。
"

/-- 正の有理数の分子は正。 -/
Statement (r : TextII.PosRat) : 0 < r.val.num := by
  Hint (strict := true) "分母が正であることを有理数に移します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (0 : ℚ) < ({r}.val.den : ℚ) := by exact_mod_cast {r}.val.den_pos`"
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  Hint "分子が正でないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "分子が非正であることを有理数に移します。"
  Hint (hidden := true) (strict := true) "入力例　`have hnq : ({r}.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt {hn})`"
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  Hint (strict := true) "非正の分子を正の分母で割ると非正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : ({r}.val.num : ℚ) / ({r}.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg {hnq} (le_of_lt {hd})`"
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  Hint "分数を元の有理数に戻します。"
  Hint (hidden := true) "入力例　`rw [Rat.num_div_den] at {hbad}`"
  rw [Rat.num_div_den] at hbad
  Hint "正の有理数であることと矛盾します。"
  Hint (hidden := true) "入力例　`exact (not_le_of_gt {r}.property) {hbad}`"
  exact (not_le_of_gt r.property) hbad

NewDefinition TextII.PosRat
NewTheorem Rat.num_div_den TextII.posRatCast div_nonpos_of_nonpos_of_nonneg not_le_of_gt

Conclusion "
### 証明を振り返る
分子が正でないと仮定すると、正の分母で割った値は 0 以下です。`Rat.num_div_den` によりその値は r 自身なので、r の正性と矛盾します。`by_contra` で背理法を使いました。分子の符号は整数の比較で判定できます。
"

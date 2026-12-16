import Game.Doc.Support
import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 39
Title "正の有理数の分子は正"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

途中で `0 < ↑(↑r).den` が分かると、どの条件に使えるでしょうか。
"

/-- 正の有理数の分子は正。 -/
Statement (r : TextII.PosRat) : 0 < r.val.num := by
  Hint (strict := true) "分母が正であることを有理数に移します。途中で使う `0 < ↑(↑{r}).den` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : (0 : ℚ) < ({r}.val.den : ℚ) := by exact_mod_cast {r}.val.den_pos`"
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  Hint (strict := true) "分子が正でないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "分子が非正であることを有理数に移します。"
  Hint (hidden := true) (strict := true) "入力例　`have hnq : ({r}.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt {hn})`"
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  Hint (strict := true) "非正の分子を正の分母で割ると非正です。途中で使う `↑(↑{r}).num / ↑(↑{r}).den ≤ 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : ({r}.val.num : ℚ) / ({r}.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg {hnq} (le_of_lt {hd})`"
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  Hint (strict := true) "分数を元の有理数に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Rat.num_div_den] at {hbad}`"
  rw [Rat.num_div_den] at hbad
  Hint (strict := true) "正の有理数であることと矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (not_le_of_gt {r}.property) {hbad}`"
  exact (not_le_of_gt r.property) hbad

NewDefinition TextII.PosRat
NewTheorem Rat.num_div_den TextII.posRatCast div_nonpos_of_nonpos_of_nonneg not_le_of_gt one_mul

Conclusion "
### 証明を振り返る
有理数の標準的な分母は正です。分数全体が正なら、分母を掛けて得られる分子も正になります。
"

import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 39
Title "正の有理数の分子は正"

Introduction "正の有理数の分子は正。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の有理数の分子は正。 -/
Statement (r : TextII.PosRat) : 0 < r.val.num := by
  Hint "分母が正であることを有理数に移します。"
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  Hint "分子が正でないと仮定します。"
  by_contra hn
  Hint "分子が非正であることを有理数に移します。"
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  Hint "非正の分子を正の分母で割ると非正です。"
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  Hint "分数を元の有理数に戻します。"
  rw [Rat.num_div_den] at hbad
  Hint "正の有理数であることと矛盾します。"
  exact (not_le_of_gt r.property) hbad

NewDefinition TextII.PosRat
NewTheorem Rat.num_div_den TextII.posRatCast

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"

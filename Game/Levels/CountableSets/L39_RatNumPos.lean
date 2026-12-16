import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 39
Title "正の有理数の分子は正"

Introduction "正の有理数の分子は正。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の有理数の分子は正。 -/
Statement (r : TextII.PosRat) : 0 < r.val.num := by
  Hint (strict := true) "分母が正であることを有理数に移します。"
  Hint (hidden := true) "入力例：`have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos`。変数名は画面に合わせてください。"
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  Hint "分子が正でないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "分子が非正であることを有理数に移します。"
  Hint (hidden := true) "入力例：`have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)`。変数名は画面に合わせてください。"
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  Hint (strict := true) "非正の分子を正の分母で割ると非正です。"
  Hint (hidden := true) "入力例：`have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)`。変数名は画面に合わせてください。"
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  Hint "分数を元の有理数に戻します。"
  Hint (hidden := true) "入力例：`rw [Rat.num_div_den] at hbad`。変数名は画面に合わせてください。"
  rw [Rat.num_div_den] at hbad
  Hint "正の有理数であることと矛盾します。"
  Hint (hidden := true) "入力例：`exact (not_le_of_gt r.property) hbad`。変数名は画面に合わせてください。"
  exact (not_le_of_gt r.property) hbad

NewDefinition TextII.PosRat
NewTheorem Rat.num_div_den TextII.posRatCast

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 分母が正であることを有理数に移します。 Lean：`have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos`\n2. 結論の否定を仮定して矛盾を導く。 分子が正でないと仮定します。 Lean：`by_contra hn`\n3. 後で利用する中間結果を証明する。 分子が非正であることを有理数に移します。 Lean：`have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)`\n4. 後で利用する中間結果を証明する。 非正の分子を正の分母で割ると非正です。 Lean：`have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)`\n5. 等式または同値を用いて書き換える。 分数を元の有理数に戻します。 Lean：`rw [Rat.num_div_den] at hbad`\n6. 得られた証明を現在の結論に適用する。 正の有理数であることと矛盾します。 Lean：`exact (not_le_of_gt r.property) hbad`"

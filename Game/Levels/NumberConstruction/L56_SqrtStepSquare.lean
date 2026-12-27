import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 56
Title "更新式の平方と 2 の差"

Introduction "
第55問で動く向きが分かりました。動きすぎて境界を越えないかを確かめるには、更新後の平方と 2 の差をどう書けばよいでしょうか。
"

/-- 更新式の平方と 2 の差。 -/
Statement (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  Hint (strict := true) "今回は分母が二乗されます。もとの分母が 0 でないことを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} + 2 ≠ 0 := by linarith`"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "更新式を開き、平方を含む分数の等式にします。"
  Hint (hidden := true) "入力例　`unfold TextII.sqrtStep`"
  unfold TextII.sqrtStep
  Hint "第55問と同じく分母を払い、平方を展開した等式を多項式として確かめます。"
  Hint (hidden := true) "入力例　`field_simp [{hd}] <;> ring`"
  field_simp [hd] <;> ring

NewTheorem TextII.sqrtStepDiff

Conclusion "
### 証明を振り返る
更新後の平方から 2 を引くと、2(q² − 2)/(q + 2)² になります。q² − 2 に正の数を掛けた形なので、平方と 2 の大小は変わりません。
"

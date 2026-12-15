import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 58
Title "更新式の平方も2未満"

Introduction "更新式の平方も2未満。定義と既習の定理を一つずつ使いましょう。"

/-- 更新式の平方も2未満。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  Hint "平方の差の等式です。"
  have he := TextII.sqrtStepSquare q h
  Hint "分子は負、分母は正です。"
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  Hint "平方が2未満であることを得ます。"
  linarith

NewTheorem TextII.sqrtStepLarger div_neg_of_neg_of_pos

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

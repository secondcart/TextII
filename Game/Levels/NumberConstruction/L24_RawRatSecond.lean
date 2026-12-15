import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 24
Title "反例の準備：第二の関係"

Introduction "反例の準備：第二の関係。定義と既習の定理を一つずつ使いましょう。"

/-- 反例の準備：第二の関係。 -/
Statement : TextII.rawRatRel (0, 0) (2, 1) := by
  Hint "交差積を計算します。"
  change (0 : ℤ) * 1 = 0 * 2
  Hint "両辺は0です。"
  norm_num

NewTheorem TextII.rawRatFirst

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

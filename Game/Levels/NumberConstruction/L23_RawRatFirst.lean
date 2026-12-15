import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 23
Title "反例の準備：第一の関係"

Introduction "反例の準備：第一の関係。定義と既習の定理を一つずつ使いましょう。"

/-- 反例の準備：第一の関係。 -/
Statement : TextII.rawRatRel (1, 1) (0, 0) := by
  Hint "交差積を計算します。"
  change (1 : ℤ) * 0 = 1 * 0
  Hint "両辺は0です。"
  norm_num

NewDefinition TextII.rawRatRel
NewTheorem TextII.halfEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

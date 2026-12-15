import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 37
Title "誤差を半分ずつに分ける"

Introduction "誤差を半分ずつに分ける。定義と既習の定理を一つずつ使いましょう。"

/-- 誤差を半分ずつに分ける。 -/
Statement (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  Hint "絶対値の三角不等式を用意します。"
  have ht := abs_sub_le a b c
  Hint "二つの誤差と三角不等式を合わせます。"
  linarith

NewTheorem TextII.seqRelSymm abs_sub_le

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

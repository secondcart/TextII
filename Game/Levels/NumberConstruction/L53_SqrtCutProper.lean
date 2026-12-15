import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 53
Title "平方根の切断：真部分集合"

Introduction "平方根の切断：真部分集合。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断：真部分集合。 -/
Statement : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  Hint "2は切断に属しません。"
  refine ⟨2, ?_⟩
  Hint "所属条件を展開します。"
  change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)
  Hint "どちらも偽です。"
  norm_num

NewTheorem TextII.sqrtCutNonempty

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

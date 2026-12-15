import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 46
Title "有理数の切断：全体ではない"

Introduction "有理数の切断：全体ではない。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：全体ではない。 -/
Statement (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  Hint "境目自身を選びます。"
  refine ⟨r, ?_⟩
  Hint "所属条件を展開します。"
  change ¬ r < r
  Hint "厳密な不等式は反射的ではありません。"
  exact lt_irrefl r

NewTheorem TextII.rationalCutNonempty

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

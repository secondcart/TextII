import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 59
Title "平方根の切断には最大元がない"

Introduction "平方根の切断には最大元がない。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断には最大元がない。 -/
Statement : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  Hint "任意の元を取ります。"
  intro q hq
  Hint "所属条件を展開します。"
  change q ≤ 0 ∨ q ^ 2 < 2 at hq
  Hint "非正か正かで場合分けします。"
  by_cases h : q ≤ 0
  Hint "非正なら1を選びます。"
  refine ⟨1, ?_, ?_⟩
  Hint "1の平方は2未満です。"
  change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2
  Hint "計算します。"
  norm_num
  Hint "1は q より大きいです。"
  linarith
  Hint "正の場合は更新式を選びます。"
  have hp : 0 < q := lt_of_not_ge h
  Hint "平方の条件を取り出します。"
  have hs := hq.resolve_left h
  Hint "更新式を証人にします。"
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  Hint "所属条件を展開します。"
  change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2
  Hint "平方の評価を使います。"
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  Hint "更新式は元より大きいです。"
  exact TextII.sqrtStepLarger q hp hs

NewTheorem TextII.sqrtStepBelow

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

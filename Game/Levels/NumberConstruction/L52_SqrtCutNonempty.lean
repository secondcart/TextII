import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 52
Title "平方根の切断：非空"

Introduction "平方根の切断：非空。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断：非空。 -/
Statement : TextII.sqrtCut.Nonempty := by
  Hint "0を元として選びます。"
  refine ⟨0, ?_⟩
  Hint "所属条件を展開します。"
  change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2
  Hint "第一の条件で十分です。"
  left
  Hint "0以下です。"
  exact le_refl 0

NewDefinition TextII.sqrtCut
NewTheorem TextII.closedRayNotCut

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 45
Title "有理数の切断：非空"

Introduction "有理数の切断：非空。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：非空。 -/
Statement (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  Hint "境目より1小さい元を選びます。"
  refine ⟨r - 1, ?_⟩
  Hint "所属を不等式にします。"
  change r - 1 < r
  Hint "不等式を証明します。"
  linarith

NewDefinition TextII.rationalCut
NewTheorem TextII.constNotRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

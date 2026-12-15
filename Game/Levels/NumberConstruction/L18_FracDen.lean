import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 18
Title "分母の非零条件"

Introduction "分母の非零条件。定義と既習の定理を一つずつ使いましょう。"

/-- 分母の非零条件。 -/
Statement (p : TextII.RatPair) : p.2.val ≠ 0 := by
  Hint "部分型に含まれる証明を取り出します。"
  exact p.2.property

NewDefinition TextII.RatPair
NewTheorem TextII.intNegMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

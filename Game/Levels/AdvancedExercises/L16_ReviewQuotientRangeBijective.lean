import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 16
Title "補充演習42.1：商型から像への全単射"

Introduction "今後の商群や商環における同型定理の考え方につながります。"

/-- 補充演習42.1：商型から像への全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint "単射性と全射性に分けます。"
  constructor
  Hint "単射性の結果を利用します。"
  exact TextII.reviewQuotientRangeInj f
  Hint "全射性の結果を利用します。"
  exact TextII.reviewQuotientRangeSurj f

NewTheorem TextII.reviewQuotientRangeSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"

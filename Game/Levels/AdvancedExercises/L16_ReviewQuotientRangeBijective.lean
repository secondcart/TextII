import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 16
Title "補充演習42.1：商型から像への全単射"

Introduction "今後の商群や商環における同型定理の考え方につながります。"

/-- 補充演習42.1：商型から像への全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint "単射性と全射性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射性の結果を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.reviewQuotientRangeInj f`。変数名は画面に合わせてください。"
  exact TextII.reviewQuotientRangeInj f
  Hint "全射性の結果を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.reviewQuotientRangeSurj f`。変数名は画面に合わせてください。"
  exact TextII.reviewQuotientRangeSurj f

NewTheorem TextII.reviewQuotientRangeSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 単射性の結果を利用します。 Lean：`exact TextII.reviewQuotientRangeInj f`\n3. 得られた証明を現在の結論に適用する。 全射性の結果を利用します。 Lean：`exact TextII.reviewQuotientRangeSurj f`"

import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 16
Title "商型から像への全単射"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

今後の商群や商環における同型定理の考え方につながります。
"

/-- 商型から像への全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint (strict := true) "単射性と全射性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective (TextII.quotientToRange {f})` です。単射性の結果を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewQuotientRangeInj {f}`"
  exact TextII.reviewQuotientRangeInj f
  Hint (strict := true) "目標は `Function.Surjective (TextII.quotientToRange {f})` です。全射性の結果を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewQuotientRangeSurj {f}`"
  exact TextII.reviewQuotientRangeSurj f

NewTheorem TextII.reviewQuotientRangeSurj

Conclusion "
### 紙の証明
f の値が一致することを同値関係に用いたので、同じ出力を持つ二つの類は等しい。また終域を f の像に取ったので、各元には原像があり、その類が商上の原像になる。よって全単射である。
"

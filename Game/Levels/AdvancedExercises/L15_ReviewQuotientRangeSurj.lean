import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 15
Title "全射条件を使って商型から像への全射を再構成"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

像の元には定義によって原像が存在します。
"

/-- 全射条件を使って商型から像への全射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint (strict := true) "誘導写像の全射条件を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.descendSurjIff (TextII.fiberSetoid {f}) (TextII.toRange {f}) (TextII.toRangeRespect {f})).mpr`"
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint (strict := true) "像を終域にした写像は全射です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.toRangeSurjective {f}`"
  exact TextII.toRangeSurjective f

NewTheorem TextII.reviewQuotientRangeInj

Conclusion "
### 証明を振り返る
像の各元にはもとの型で原像があります。その原像の類を選べば商を通しても目的の元に届くため、誘導写像は全射です。
"

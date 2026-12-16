import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 15
Title "全射条件を使って商型から像への全射を再構成"

Introduction "像の元には定義によって原像が存在します。"

/-- 全射条件を使って商型から像への全射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "誘導写像の全射条件を適用します。"
  Hint (hidden := true) "入力例：`apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr`。変数名は画面に合わせてください。"
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "像を終域にした写像は全射です。"
  Hint (hidden := true) "入力例：`exact TextII.toRangeSurjective f`。変数名は画面に合わせてください。"
  exact TextII.toRangeSurjective f

NewTheorem TextII.reviewQuotientRangeInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 誘導写像の全射条件を適用します。 Lean：`apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr`\n2. 得られた証明を現在の結論に適用する。 像を終域にした写像は全射です。 Lean：`exact TextII.toRangeSurjective f`"

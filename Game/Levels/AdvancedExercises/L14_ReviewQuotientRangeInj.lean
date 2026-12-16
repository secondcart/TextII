import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 14
Title "単射条件を使って商型から像への単射を再構成"

Introduction "第16ワールドの定理を今回の一般的な単射条件で再構成します。"

/-- 単射条件を使って商型から像への単射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "誘導写像の単射条件を適用します。"
  Hint (hidden := true) "入力例：`apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr`。変数名は画面に合わせてください。"
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "同じ値を持つ代表元を取ります。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "直前の補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.reviewRangeFiber f a b h`。変数名は画面に合わせてください。"
  exact TextII.reviewRangeFiber f a b h

NewTheorem TextII.reviewRangeFiber

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 誘導写像の単射条件を適用します。 Lean：`apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr`\n2. 仮定を置くか、任意の対象を固定する。 同じ値を持つ代表元を取ります。 Lean：`intro a b h`\n3. 得られた証明を現在の結論に適用する。 直前の補助定理を使います。 Lean：`exact TextII.reviewRangeFiber f a b h`"

import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 14
Title "単射条件を使って商型から像への単射を再構成"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

第16ワールドの定理を今回の一般的な単射条件で再構成します。
"

/-- 単射条件を使って商型から像への単射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint (strict := true) "誘導写像の単射条件を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.descendInjIff (TextII.fiberSetoid {f}) (TextII.toRange {f}) (TextII.toRangeRespect {f})).mpr`"
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint (strict := true) "同じ値を持つ代表元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "目標は `(TextII.fiberSetoid {f}) {a} {b}` です。直前の補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewRangeFiber {f} {a} {b} {h}`"
  exact TextII.reviewRangeFiber f a b h

NewTheorem TextII.reviewRangeFiber

Conclusion "
### 証明を振り返る
像で同じ値を取る入力は同じ類になります。したがって入力をファイバーごとにまとめた後には、異なる類が同じ像の元に写ることはありません。
"

import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 17
Title "商型と像の全単射は代表元の値を保つ"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

ここでの同型は集合としての全単射を指します。
"

/-- 商型と像の全単射は代表元の値を保つ。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  Hint (strict := true) "構成した Equiv の正方向はもとの誘導写像です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.quotientRangeEquiv
NewTheorem TextII.reviewQuotientRangeBijective

Conclusion "
### 証明を振り返る
全単射にまとめた後も、a の類を写した値は f a のままです。抽象的な等濃に加えて、各入力がどこへ移るかも特定できました。
"

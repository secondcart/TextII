import Game.Topics.OrderRelations

World "OrderRelations"
Level 6
Title "実数の比較可能性"

Introduction "
全順序は半順序に比較可能性を加えたものです。IsTotalRel は比較可能性だけを表します。
"

/-- 実数の比較可能性。 -/
Statement : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  Hint (strict := true) "任意の実数を二つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b`"
  intro a b
  Hint (strict := true) "通常の実数の順序では少なくとも一方向に大小関係があります。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_total {a} {b}`"
  exact le_total a b

NewDefinition TextII.IsTotalRel
NewTheorem le_total TextII.dvdPartial

Conclusion "
### 証明を振り返る
実数 a と b では、a ≤ b と b ≤ a の少なくとも一方が成り立ちます。等しいときは両方が成り立つので、二者択一を要求していません。
"

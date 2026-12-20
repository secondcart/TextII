import Game.Topics.OrderRelations

World "OrderRelations"
Level 6
Title "実数の比較可能性"

Introduction "
4 と 6 はどちらも相手を割り切れません。実数の通常の大小関係では、比較できない組があるでしょうか。`TextII.IsTotalRel` が表すのは比較可能性です。半順序にこの性質を加えると全順序になります。
"

/-- 実数の比較可能性。 -/
Statement : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  Hint "任意の実数を二つ取ります。"
  Hint (hidden := true) "入力例　`intro a b`"
  intro a b
  Hint "通常の実数の順序では少なくとも一方向に大小関係があります。"
  Hint (hidden := true) "入力例　`exact le_total {a} {b}`"
  exact le_total a b

NewDefinition TextII.IsTotalRel
NewTheorem le_total TextII.dvdPartial

Conclusion "
### 証明を振り返る
実数 a と b では、a ≤ b と b ≤ a の少なくとも一方が成り立ちます。等しいときは両方が成り立つので、二者択一を要求していません。
"

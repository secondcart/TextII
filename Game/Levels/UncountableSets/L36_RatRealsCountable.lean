import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 36
Title "実数内の有理数全体は可算"

Introduction "
実数全体を有理数と無理数に分けます。一方の可算性と全体の非可算性を使うと、もう一方の大きさはどう制約されるでしょうか。

ここで示すのは `TextII.rationalReals.Countable` です。
"

/-- 実数内の有理数全体は可算。 -/
Statement : TextII.rationalReals.Countable := by
  Hint (strict := true) "第19ワールドの有理数の可算性を型クラスとして導入します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable ℚ := TextII.rationalsCountable`"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint (strict := true) "可算型からの写像の像は可算です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countableRange (fun q : ℚ => (q : ℝ))`"
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

NewDefinition TextII.rationalReals

Conclusion "
### 証明を振り返る
各有理数を実数に写すと、有理数として表せる実数をすべて尽くします。可算集合の像なので、実数の中に置いても可算です。
"

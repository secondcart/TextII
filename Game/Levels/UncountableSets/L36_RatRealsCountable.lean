import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 36
Title "実数内の有理数全体は可算"

Introduction "
実数直線のうち、有理数で表せる点だけに絞るとどうでしょうか。

第19回で扱った型 `ℚ` と、実数の部分集合 `TextII.rationalReals` を結ぶ写像の像を考えます。
"

/-- 実数内の有理数全体は可算。 -/
Statement : TextII.rationalReals.Countable := by
  Hint (strict := true) "第19回の有理数の可算性を型クラスとして導入します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable ℚ := TextII.rationalsCountable`"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint "第19回で、可算な型を定義域とする写像の値域について何を示しましたか。"
  Hint (hidden := true) "入力例　`apply TextII.countableRange`"
  apply TextII.countableRange

NewDefinition TextII.rationalReals

NewTheorem TextII.natRealStrict

Conclusion "
### 証明を振り返る
有理数は可算です。実数への型変換で得られる値域も、可算な型からの写像の像なので可算です。稠密であることは可算性と両立します。
"

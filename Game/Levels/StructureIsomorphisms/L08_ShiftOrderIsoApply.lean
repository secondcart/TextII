import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 8
Title "OrderIsoは順序の同値を持つ"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

Equiv は全単射のみ、OrderIso は順序の保存と反映まで含むデータです。
"

/-- OrderIsoは順序の同値を持つ。 -/
Statement (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  Hint (strict := true) "証明済みの順序の同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.shiftOrderIff {x} {y}`"
  exact TextII.shiftOrderIff x y

NewDefinition TextII.shiftOrderIso OrderIso
NewTheorem TextII.shiftOrderIff

Conclusion "
### 証明を振り返る
順序同型は、変換前後の比較が同値であることを持っています。平行移動で確かめた二方向の含意を一つの性質として使えます。
"

import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 10
Title "二元の鎖の反射性"

Introduction "
第9問の順序に、`false` から `true` への比較を一つ加えたらどうなるでしょうか。

`TextII.chainOrder x y` は `x = y ∨ (x = false ∧ y = true)` です。まず各元をそれ自身と比較します。
"

/-- 二元の鎖の反射性。 -/
Statement : TextII.RelRefl TextII.chainOrder := by
  Hint "反射性を確かめる元を受け取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "同じ元どうしなら、選言のどちらが常に成り立ちますか。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "両辺が同じ等式を閉じましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.chainOrder
NewTheorem TextII.eqOrderPartial

Conclusion "
### 証明を振り返る
新しい比較を加えても、等号に当たる左側の条件が残るので反射性が成り立ちます。
"

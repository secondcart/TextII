import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 8
Title "OrderIsoは順序の同値を持つ"

Introduction "Equiv は全単射のみ、OrderIso は順序の保存と反映まで含むデータです。"

/-- OrderIsoは順序の同値を持つ。 -/
Statement (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  Hint "順序同型の元の写像を明示します。"
  change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y
  Hint "証明済みの順序の同値を使います。"
  exact TextII.shiftOrderIff x y

NewDefinition TextII.shiftOrderIso OrderIso
NewTheorem TextII.shiftOrderIff

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

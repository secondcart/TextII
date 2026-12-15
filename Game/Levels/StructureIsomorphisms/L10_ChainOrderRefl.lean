import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 10
Title "二元の鎖の反射性"

Introduction "二元の鎖の反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の反射性。 -/
Statement : TextII.RelRefl TextII.chainOrder := by
  Hint "任意の元を取ります。"
  intro x
  Hint "等号の場合を選びます。"
  left
  Hint "反射性です。"
  rfl

NewDefinition TextII.chainOrder
NewTheorem TextII.eqOrderPartial

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

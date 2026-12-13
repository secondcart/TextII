import Game.Topics.OrderRelations

World "OrderRelations"
Level 35
Title "一点集合の包含の補助定理"

Introduction "一点集合が冪集合に属する条件を復習します。"

/-- 一点集合の包含の補助定理。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  Hint "一点集合の任意の元を取ります。"
  intro x hx
  Hint "元が a に等しいことを取り出します。"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint "x を a に置き換えます。"
  subst x
  Hint "a が X に属する仮定を使います。"
  exact ha

NewTheorem TextII.powersetLeast

Conclusion "この補助定理を使うと反例の所属条件が簡単になります。"

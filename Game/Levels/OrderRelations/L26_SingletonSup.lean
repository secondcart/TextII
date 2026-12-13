import Game.Topics.OrderRelations

World "OrderRelations"
Level 26
Title "一点集合二つの上限"

Introduction "上界のうち最小の集合は 1 と 2 だけを含む集合です。"

/-- 一点集合二つの上限。表示された命題を証明してください。 -/
Statement : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  Hint "上界性と最小性に分けます。"
  constructor
  Hint "上界の必要十分条件を使います。"
  apply (TextII.singletonUpperIff _).mpr
  Hint "1 と 2 の所属を示します。"
  constructor
  Hint "1 は二元集合に属します。"
  simp
  Hint "2 も二元集合に属します。"
  simp
  Hint "任意の上界 U と二元集合の元 x を取ります。"
  intro U hU x hx
  Hint "U は 1 と 2 を含みます。"
  have h := (TextII.singletonUpperIff U).mp hU
  Hint "二元集合の所属は選言です。"
  change x = 1 ∨ x = 2 at hx
  Hint "x が 1 か 2 かに分けます。"
  rcases hx with heq | heq
  Hint "x を 1 に置き換えます。"
  subst x
  Hint "U の第一の所属を使います。"
  exact h.1
  Hint "x を 2 に置き換えます。"
  subst x
  Hint "U の第二の所属を使います。"
  exact h.2

NewTheorem TextII.singletonUpperIff

Conclusion "この集合は元の二つの一点集合のどちらでもありません。"

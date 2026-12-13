import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 4
Title "一点集合が冪集合に属する条件"

Introduction "a 一つからなる集合が A の部分集合であることと、a が A に属することは同値です。"

/-- 一点集合が冪集合に属する条件。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  Hint "`change` で左辺を a の一点集合が A に含まれるという条件に変えます。集合は半角の波括弧で表します。"
  change ({a} : Set α) ⊆ A ↔ a ∈ A
  Hint "同値を二方向の含意に分けます。"
  constructor
  Hint "一点集合が A の部分集合であると仮定します。"
  intro h
  Hint "a がその一点集合に属することを示せば十分です。"
  apply h
  Hint "一点集合への所属は a = a と同値です。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "逆方向では a ∈ A が仮定です。"
  intro ha
  Hint "一点集合の任意の元 x を取ります。"
  intro x hx
  Hint "`have` で一点集合への所属から x = a を取り出します。"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint "x を a に置き換えます。"
  subst x
  Hint "目標 a ∈ A は仮定 ha です。"
  exact ha

Conclusion "冪集合の元と元の集合の元を混同しないことが大切です。"

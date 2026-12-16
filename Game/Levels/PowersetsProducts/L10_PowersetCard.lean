import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 10
Title "命題9.3：冪集合の要素数"

Introduction "有限集合の各元について入れるか入れないかを選ぶと、一つの部分集合が決まります。n 個なら 2^n 通りです。Mathlib の定理を利用し、帰納法による一般証明はここでは扱いません。"

/-- 命題9.3：冪集合の要素数。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  Hint "Mathlib の  がちょうどこの命題を表しています。"
  Hint (hidden := true) "Mathlib の `Finset.card_powerset A` がちょうどこの命題を表しています。"
  exact Finset.card_powerset A

NewTheorem Finset.card_powerset

Conclusion "空の有限集合にも公式は適用でき、部分集合は一つです。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact Finset.card_powerset A`"

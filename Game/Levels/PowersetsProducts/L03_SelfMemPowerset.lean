import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 3
Title "集合自身は冪集合の元"

Introduction "A 自身も A の部分集合です。包含の定義に戻って証明します。"

/-- 集合自身は冪集合の元。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint "冪集合への所属を `change A ⊆ A` で展開します。"
  change A ⊆ A
  Hint "任意の x が A に属すると仮定します。"
  intro x hx
  Hint "ゴールは仮定 hx と一致します。"
  exact hx

Conclusion "空集合と A 自身は常に冪集合の元ですが、A が空なら同じ元です。"

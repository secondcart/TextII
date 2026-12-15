import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 2
Title "集合は自身の冪集合に属する"

Introduction "集合は自身の冪集合に属する。定義と仮定の意味を確認しながら証明しましょう。"

/-- 集合は自身の冪集合に属する。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint "冪集合への所属を部分集合の条件に変えます。"
  change A ⊆ A
  Hint "任意の元 x と所属の証明 hx を取ります。"
  intro x hx
  Hint "同じ所属条件がゴールなので hx を使います。"
  exact hx


Conclusion "集合は自身の冪集合に属するを確認しました。"

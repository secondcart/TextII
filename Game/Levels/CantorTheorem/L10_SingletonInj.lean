import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 10
Title "一元集合への写像は単射"

Introduction "一元集合への写像は単射。定義と仮定の意味を確認しながら証明しましょう。"

/-- 一元集合への写像は単射。 -/
Statement {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  Hint "二つの入力と出力の等号を取ります。"
  intro a b h
  Hint "元 a は自身の一元集合に属します。"
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  Hint "一元集合の等号を所属条件に適用します。"
  rw [h] at ha
  Hint "写像の値を一元集合として明示します。"
  change a ∈ ({b} : Set α) at ha
  Hint "一元集合の所属条件から入力の等号を得ます。"
  exact Set.mem_singleton_iff.mp ha

NewTheorem TextII.cantorSingletonMem

Conclusion "一元集合への写像は単射を確認しました。"

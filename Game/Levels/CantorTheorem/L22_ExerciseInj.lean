import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 22
Title "演習21.2(1)-A：二元集合から冪集合への単射"

Introduction "演習21.2(1)-A：二元集合から冪集合への単射。定義と仮定の意味を確認しながら証明しましょう。"

/-- 演習21.2(1)-A：二元集合から冪集合への単射。 -/
Statement : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  Hint "一元集合への写像の一般定理を二元集合 Bool に適用します。"
  exact TextII.cantorSingletonInj

NewTheorem TextII.cantorSingletonInj

Conclusion "演習21.2(1)-A：二元集合から冪集合への単射を確認しました。"

import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 20
Title "冪集合の階層をさらに進める"

Introduction "冪集合の階層をさらに進める。定義と仮定の意味を確認しながら証明しましょう。"

/-- 冪集合の階層をさらに進める。 -/
Statement (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  Hint "元の型として二重の冪集合を選びます。"
  exact TextII.cantorStrict (Set (Set α))


Conclusion "冪集合の階層をさらに進めるを確認しました。"

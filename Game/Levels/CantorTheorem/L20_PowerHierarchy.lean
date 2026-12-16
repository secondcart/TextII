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
  Hint (hidden := true) "入力例：`exact TextII.cantorStrict (Set (Set α))`。変数名は画面に合わせてください。"
  exact TextII.cantorStrict (Set (Set α))


Conclusion "冪集合の階層をさらに進めるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 元の型として二重の冪集合を選びます。 Lean：`exact TextII.cantorStrict (Set (Set α))`"

import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 18
Title "三元集合の例：対角集合はどの像とも異なる"

Introduction "三元集合の例：対角集合はどの像とも異なる。定義と仮定の意味を確認しながら証明しましょう。"

/-- 三元集合の例：対角集合はどの像とも異なる。 -/
Statement (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  Hint "すべての場合を再計算せず、一般定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.cantorDiagonalNe TextII.cantorThreeMap x`。変数名は画面に合わせてください。"
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x


Conclusion "三元集合の例：対角集合はどの像とも異なるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 すべての場合を再計算せず、一般定理を使います。 Lean：`exact TextII.cantorDiagonalNe TextII.cantorThreeMap x`"

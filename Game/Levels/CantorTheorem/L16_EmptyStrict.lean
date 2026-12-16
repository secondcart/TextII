import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 16
Title "空集合にもCantorの定理が成立"

Introduction "空集合にもCantorの定理が成立。定義と仮定の意味を確認しながら証明しましょう。"

/-- 空集合にもCantorの定理が成立。 -/
Statement : TextII.SizeLT Empty (Set Empty) := by
  Hint "一般定理に空の型を代入します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorStrict Empty`。変数名は画面に合わせてください。"
  exact TextII.cantorStrict Empty

NewTheorem TextII.cantorStrict

Conclusion "空集合にもCantorの定理が成立を確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一般定理に空の型を代入します。 Lean：`exact TextII.cantorStrict Empty`"

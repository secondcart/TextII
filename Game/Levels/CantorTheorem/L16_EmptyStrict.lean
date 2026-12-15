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
  exact TextII.cantorStrict Empty

NewTheorem TextII.cantorStrict

Conclusion "空集合にもCantorの定理が成立を確認しました。"

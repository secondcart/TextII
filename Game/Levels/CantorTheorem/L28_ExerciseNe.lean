import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 28
Title "演習21.2(2)-B：二つの像と異なる"

Introduction "演習21.2(2)-B：二つの像と異なる。定義と仮定の意味を確認しながら証明しましょう。"

/-- 演習21.2(2)-B：二つの像と異なる。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  Hint "二つの不一致を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "一般定理を false に適用します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorDiagonalNe TextII.cantorTwoMap false`。変数名は画面に合わせてください。"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  Hint "同じ一般定理を true に適用します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorDiagonalNe TextII.cantorTwoMap true`。変数名は画面に合わせてください。"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

NewTheorem TextII.cantorExerciseNe

Conclusion "演習21.2(2)-B：二つの像と異なるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの不一致を別々に示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 一般定理を false に適用します。 Lean：`exact TextII.cantorDiagonalNe TextII.cantorTwoMap false`\n3. 得られた証明を現在の結論に適用する。 同じ一般定理を true に適用します。 Lean：`exact TextII.cantorDiagonalNe TextII.cantorTwoMap true`"

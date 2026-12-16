import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 24
Title "二元集合の要素数は2"

Introduction "二元集合の要素数は2。定義と仮定の意味を確認しながら証明しましょう。"

/-- 二元集合の要素数は2。 -/
Statement : Fintype.card Bool = 2 := by
  Hint "Bool の有限型インスタンスから要素数を計算します。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide


Conclusion "二元集合の要素数は2を確認しました。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Bool の有限型インスタンスから要素数を計算します。 Lean：`decide`"

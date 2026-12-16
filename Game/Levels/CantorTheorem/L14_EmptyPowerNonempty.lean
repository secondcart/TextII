import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 14
Title "空集合の冪集合は空ではない"

Introduction "空集合の冪集合は空ではない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 空集合の冪集合は空ではない。 -/
Statement : Nonempty (Set Empty) := by
  Hint "空集合自身が冪集合の一つの元です。"
  Hint (hidden := true) "入力例：`exact ⟨(∅ : Set Empty)⟩`。変数名は画面に合わせてください。"
  exact ⟨(∅ : Set Empty)⟩


Conclusion "空集合の冪集合は空ではないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 空集合自身が冪集合の一つの元です。 Lean：`exact ⟨(∅ : Set Empty)⟩`"

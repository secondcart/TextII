import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 31
Title "復号写像は全射"

Introduction "復号写像は全射。定義と仮定の意味を確認しながら証明しましょう。"

/-- 復号写像は全射。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  Hint "任意の出力 S を取ります。"
  Hint (hidden := true) "入力例：`intro S`。変数名は画面に合わせてください。"
  intro S
  Hint "原像として符号 i S を選び、復元の定理を使います。"
  Hint (hidden := true) "入力例：`exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩`。変数名は画面に合わせてください。"
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

NewTheorem TextII.cantorDecodeEncode

Conclusion "復号写像は全射を確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の出力 S を取ります。 Lean：`intro S`\n2. 得られた証明を現在の結論に適用する。 原像として符号 i S を選び、復元の定理を使います。 Lean：`exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩`"

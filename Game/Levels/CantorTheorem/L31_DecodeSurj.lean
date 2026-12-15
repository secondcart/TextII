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
  intro S
  Hint "原像として符号 i S を選び、復元の定理を使います。"
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

NewTheorem TextII.cantorDecodeEncode

Conclusion "復号写像は全射を確認しました。"

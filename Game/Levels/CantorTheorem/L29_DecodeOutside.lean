import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 29
Title "復号写像：原像がない場合"

Introduction "復号写像：原像がない場合。定義と仮定の意味を確認しながら証明しましょう。"

/-- 復号写像：原像がない場合。 -/
Statement {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  Hint "任意の命題について古典的な判定を利用します。"
  classical
  Hint "復号写像の定義を展開します。"
  unfold TextII.cantorDecode
  Hint "原像が存在しないので条件分岐の偽側を使います。"
  rw [dif_neg hx]

NewDefinition TextII.cantorDecode
NewTheorem TextII.cantorDecodeOutside

Conclusion "復号写像：原像がない場合を確認しました。"

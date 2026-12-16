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
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "復号写像の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.cantorDecode`。変数名は画面に合わせてください。"
  unfold TextII.cantorDecode
  Hint "原像が存在しないので条件分岐の偽側を使います。"
  Hint (hidden := true) "入力例：`rw [dif_neg hx]`。変数名は画面に合わせてください。"
  rw [dif_neg hx]

NewDefinition TextII.cantorDecode
NewTheorem TextII.cantorDecodeOutside

Conclusion "復号写像：原像がない場合を確認しました。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 任意の命題について古典的な判定を利用します。 Lean：`classical`\n2. 定義を展開する。 復号写像の定義を展開します。 Lean：`unfold TextII.cantorDecode`\n3. 等式または同値を用いて書き換える。 原像が存在しないので条件分岐の偽側を使います。 Lean：`rw [dif_neg hx]`"

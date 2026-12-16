import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 18
Title "単射性の準備：両方とも外側"

Introduction "両方が A* の外なら、両辺に g を適用すると元の入力に戻ります。ここでは g の単射性は不要です。"

/-- 単射性の準備：両方とも外側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint (strict := true) "出力の等号の両辺に g を適用します。"
  Hint (hidden := true) "入力例：`have h := congrArg g heq`。変数名は画面に合わせてください。"
  have h := congrArg g heq
  Hint "両辺を元の入力に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h`。変数名は画面に合わせてください。"
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  Hint "得られた入力の等号を使います。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.sbBothInside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 出力の等号の両辺に g を適用します。 Lean：`have h := congrArg g heq`\n2. 等式または同値を用いて書き換える。 両辺を元の入力に書き換えます。 Lean：`rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h`\n3. 得られた証明を現在の結論に適用する。 得られた入力の等号を使います。 Lean：`exact h`"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 18
Title "単射性の準備：両方とも外側"

Introduction "
両方が A* の外なら、両辺に g を適用すると元の入力に戻ります。ここでは g の単射性は不要です。
"

/-- 単射性の準備：両方とも外側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint (strict := true) "出力の等号の両辺に {g} を適用します。途中で使う `{g} (TextII.sbMap {f} {g} {a}) = {g} (TextII.sbMap {f} {g} {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg {g} {heq}`"
  have h := congrArg g heq
  Hint (strict := true) "両辺を元の入力に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.sbOutside {f} {g} {a} {ha}, TextII.sbOutside {f} {g} {b} {hb}] at {h}`"
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  Hint (strict := true) "得られた入力の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.sbBothInside

Conclusion "
### 証明を振り返る
外側の二元の出力が等しければ、両辺に g を作用させてそれぞれの入力を復元できます。したがって入力も一致します。
"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 18
Title "単射性：両方とも外側"

Introduction "
第17問と違い、二つの入力がどちらも外側です。選ばれた原像を具体的に知らなくても、等しい出力から入力を取り戻せますか。
"

/-- 単射性：両方とも外側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint (strict := true) "出力の等号の両辺に {g} を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg {g} {heq}`"
  have h := congrArg g heq
  Hint "両辺を元の入力に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.sbOutside {f} {g} {a} {ha}, TextII.sbOutside {f} {g} {b} {hb}] at {h}`"
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  Hint "得られた入力の等号を使います。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.sbBothInside

Conclusion "
### 証明を振り返る
出力の等号の両辺に g を作用させると、第16問によってそれぞれ元の入力に戻ります。等しいものに同じ写像を作用させただけなので、g の単射性は使いません。
"

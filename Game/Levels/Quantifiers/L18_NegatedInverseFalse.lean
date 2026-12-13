import Game.Topics.Quantifiers

World "Quantifiers"
Level 18
Title "否定文を作ることと真偽の判定"

Introduction "
前問の否定は ∃ x, ∀ y, x+y≠0 です。正しく否定した文であっても真とは限りません。その否定文が偽であることを示します。
"

/-- 否定文を作ることと真偽の判定。表示された命題を証明してください。 -/
Statement : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  Hint "`intro h` で否定文が真だと仮定します。"
  intro h
  Hint "`rcases {h} with ⟨x, hx⟩` で証人と全称命題を得ます。"
  rcases h with ⟨x, hx⟩
  Hint "y=-x の場合の不等号を使います。`apply {hx} (-{x})`。"
  apply hx (-x)
  Hint "`ring` で x+(-x)=0 を示し矛盾します。"
  ring

Conclusion "
否定の形式を正しく作る作業と、その命題の真偽を判定する作業は別です。
"

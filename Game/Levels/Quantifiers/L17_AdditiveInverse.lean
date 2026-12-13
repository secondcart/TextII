import Game.Topics.Quantifiers

World "Quantifiers"
Level 17
Title "任意の実数には和を0にする相手がある"

Introduction "
量化命題の真偽を考えます。任意の x に対し、和を0にする y を選びます。
"

/-- 任意の実数には和を0にする相手がある。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  Hint "`intro x` で実数を固定します。"
  intro x
  Hint "反数を選びます。`refine ⟨-{x}, ?_⟩`。"
  refine ⟨-x, ?_⟩
  Hint "`ring` で x+(-x)=0 を示します。"
  ring

Conclusion "
y は x に依存して構いません。この命題は真です。
"

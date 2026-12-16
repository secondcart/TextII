import Game.Topics.Quantifiers

World "Quantifiers"
Level 17
Title "任意の実数には和を0にする相手がある"

Introduction "
量化命題の真偽を考えます。任意の x に対し、和を0にする y を選びます。
"

/-- 任意の実数には和を0にする相手がある。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で実数を固定します。"
  intro x
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "反数を選びます。`refine ⟨-{x}, ?_⟩`。"
  refine ⟨-x, ?_⟩
  Hint "環の演算規則で多項式の等式を確認する。"
  Hint (hidden := true) "`ring` で x+(-x)=0 を示します。"
  ring

Conclusion "
y は x に依存して構いません。この命題は真です。
"

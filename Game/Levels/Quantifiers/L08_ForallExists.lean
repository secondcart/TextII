import Game.Topics.Quantifiers

World "Quantifiers"
Level 8
Title "任意の実数より大きい実数が存在する"

Introduction "
∀ x の後に ∃ y があるため、選ぶ y は x に依存して構いません。
"

/-- 任意の実数より大きい実数が存在する。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で任意の実数を導入します。"
  intro x
  Hint "存在を示すための具体的な証人を選ぶ。"
  Hint (hidden := true) "xより1大きい実数を選びます。`use {x} + 1`。"
  use x + 1
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "x+1>x を `linarith` で証明します。"
  linarith

Conclusion "
証人 y は先に固定された x を使って選べます。
"

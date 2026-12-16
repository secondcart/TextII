import Game.Topics.Quantifiers

World "Quantifiers"
Level 1
Title "任意の実数の平方は非負"

Introduction "
全称命題は特定の数を選ぶのではなく、任意の実数について証明します。
"

/-- 任意の実数の平方は非負。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で任意の実数を固定します。"
  intro x
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "平方の非負性を表す `exact sq_nonneg {x}` を使います。"
  exact sq_nonneg x

Conclusion "
x に特別な条件を課さず証明したため、すべての実数について成り立ちます。
"

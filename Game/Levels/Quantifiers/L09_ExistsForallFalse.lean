import Game.Topics.Quantifiers

World "Quantifiers"
Level 9
Title "すべての実数より大きい実数は存在しない"

Introduction "
前問と量化順序が逆です。一つの y がすべての x より大きいと仮定し、矛盾を導きます。
"

/-- すべての実数より大きい実数は存在しない。表示された命題を証明してください。 -/
Statement : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  Hint "`intro h` でそのような y が存在すると仮定します。"
  intro h
  Hint "`rcases {h} with ⟨y, hy⟩` で y と全称命題を取り出します。"
  rcases h with ⟨y, hy⟩
  Hint "x に y+1 を代入します。`have hbad : {y} > {y} + 1 := {hy} ({y} + 1)`。"
  have hbad : y > y + 1 := hy (y + 1)
  Hint "y>y+1 は矛盾です。`linarith`。"
  linarith

Conclusion "
∃ y が先なら、y を x に応じて選び直せません。量化の順序を一般に交換することはできません。
"

import Game.Topics.Quantifiers

World "Quantifiers"
Level 9
Title "すべての実数より大きい実数は存在しない"

Introduction "
前問と量化順序が逆です。一つの y がすべての x より大きいと仮定し、矛盾を導きます。
"

/-- すべての実数より大きい実数は存在しない。表示された命題を証明してください。 -/
Statement : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` でそのような y が存在すると仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨y, hy⟩` で y と全称命題を取り出します。"
  rcases h with ⟨y, hy⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "x に y+1 を代入します。`have hbad : {y} > {y} + 1 := {hy} ({y} + 1)`。"
  have hbad : y > y + 1 := hy (y + 1)
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "y>y+1 は矛盾です。`linarith`。"
  linarith

Conclusion "
∃ y が先なら、y を x に応じて選び直せません。量化の順序を一般に交換することはできません。
"

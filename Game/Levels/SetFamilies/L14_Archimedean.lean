import Game.Topics.SetFamilies

World "SetFamilies"
Level 14
Title "Archimedes性：実数より大きい自然数"

Introduction "実数 x より大きな自然数が存在します。教科書と同様に今回はArchimedes性を既知として使い、証明は実数論に譲ります。(n : ℝ) は自然数を実数へ型変換したものです。"

/-- Archimedes性：実数より大きい自然数。表示された命題を証明してください。 -/
Statement (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact exists_nat_gt x` でArchimedes性を適用します。"
  exact exists_nat_gt x

NewTheorem exists_nat_gt

Conclusion "自然数は実数全体を上から抑えることができません。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact exists_nat_gt x`"

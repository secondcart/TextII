import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 29
Title "比較列で true になる位置"

Introduction "
第28問と同じ位置で、今度は比較する有理数が `x` より小さいと分かっています。どのビットになりますか。
"

/-- 比較列で true になる位置。 -/
Statement (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  Hint "`{h}` は比較の条件そのものです。定義と一緒に `simp` に渡しましょう。"
  Hint (hidden := true) "入力例　`simp [TextII.psi, {h}]`"
  simp [TextII.psi, h]

NewTheorem TextII.psiBitFalse

Conclusion "
### 証明を振り返る
有理数が `x` より小さければ、その位置は `true` です。同じ有理数が何度現れても、比較の答えは変わりません。
"

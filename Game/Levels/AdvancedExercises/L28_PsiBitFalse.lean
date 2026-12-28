import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 28
Title "比較列で false になる位置"

Introduction "
位置 `n` の有理数が `x` とちょうど等しければ、どちらのビットが記録されるでしょうか。

比較列 `ψ(x)` を `TextII.psi x` と書きます。位置 `n` には、`TextII.ratEnum n` が `x` より小さいときに `true`、それ以外のときに `false` を置きます。
"

/-- 比較列で false になる位置。 -/
Statement (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  Hint "`TextII.psi` の定義を開くと、条件分岐のどちらを `{h}` で選べますか。"
  Hint (hidden := true) "入力例　`simp [TextII.psi, {h}]`"
  simp [TextII.psi, h]

NewDefinition TextII.psi
NewTheorem TextII.ratIndexBetween

Conclusion "
### 証明を振り返る
`q < x` が成り立たない位置では `false` です。`q = x` でも不等式は成り立ちません。Lean は実数の大小の判定を古典論理で補うので、この定義から任意の実数を比較する計算手順が得られるわけではありません。
"

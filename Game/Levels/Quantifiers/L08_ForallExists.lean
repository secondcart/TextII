import Game.Topics.Quantifiers

World "Quantifiers"
Level 8
Title "任意の実数より大きい実数が存在する"

Introduction "
第1回第9問では、与えられた実数より大きい実数を一つ選びました。今回は `∀` と `∃` の順序に注目しましょう。`y` を選ぶ時点で、`x` の値はもう与えられているでしょうか。
"

/-- 任意の実数より大きい実数が存在する。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  Hint "後で選ぶ y は x に依存して構いません。先に x を任意に固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "どんな実数が与えられても、数直線でそれより右にある点をどう作れますか。"
  Hint (hidden := true) "入力例　`use {x} + 1`"
  use x + 1
  Hint "選んだ数と最初の数の差は、いつも正になるでしょうか。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
x が決まった後で y = x+1 と置くと y−x = 1 > 0 です。先に選ばれた x に応じて y を選び直せることが、この量化の順序の意味です。
"

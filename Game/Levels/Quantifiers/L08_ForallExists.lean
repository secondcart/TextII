import Game.Topics.Quantifiers

World "Quantifiers"
Level 8
Title "任意の実数より大きい実数が存在する"

Introduction "
∀ x の後に ∃ y があるため、選ぶ y は x に依存して構いません。

ここで示すのは `∀ (x : ℝ), ∃ y, y > x` です。
"

/-- 任意の実数より大きい実数が存在する。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  Hint (strict := true) "後で選ぶ y は x に依存して構いません。先に x を任意に固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "どんな x からでも、それに 1 を足せばより大きい数を作れます。"
  Hint (hidden := true) (strict := true) "入力例　`use {x} + 1`"
  use x + 1
  Hint (strict := true) "両辺から x を引くと、比較すべき差は正の数 1 です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
x が決まった後で y = x+1 と置くと y−x = 1 > 0 です。先に選ばれた x に応じて y を選び直せることが、この量化の順序の意味です。
"

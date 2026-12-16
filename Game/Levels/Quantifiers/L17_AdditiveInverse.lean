import Game.Topics.Quantifiers

World "Quantifiers"
Level 17
Title "任意の実数には和を0にする相手がある"

Introduction "
量化命題の真偽を考えます。任意の x に対し、和を0にする y を選びます。

ここで示すのは `∀ (x : ℝ), ∃ y, x + y = 0` です。
"

/-- 任意の実数には和を0にする相手がある。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  Hint (strict := true) "y は最初に与えられる x に応じて選べます。x を固定しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "足して 0 になる相手は、符号を反転した数です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-{x}, ?_⟩`"
  refine ⟨-x, ?_⟩
  Hint (strict := true) "選んだ数を x に足すと、二つの項は打ち消し合います。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
x が決まったら y = −x を選べます。実際に x + (−x) = 0 です。足して 0 にする相手は最初の数によって変わります。
"

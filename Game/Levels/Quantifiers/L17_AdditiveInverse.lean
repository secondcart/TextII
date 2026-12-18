import Game.Topics.Quantifiers

World "Quantifiers"
Level 17
Title "任意の実数には和を0にする相手がある"

Introduction "
与えられた実数に応じて、和を 0 にする相手を選びましょう。次の問題では、この主張を否定した文の真偽を調べます。
"

/-- 任意の実数には和を0にする相手がある。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  Hint "y は最初に与えられる x に応じて選べます。x を固定しましょう。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "最初の数が決まったとき、和を 0 にするにはどんな数を足せばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨-{x}, ?_⟩`"
  refine ⟨-x, ?_⟩
  Hint "選んだ数を x に足すと、二つの項は打ち消し合います。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
x が決まったら y = −x を選べます。実際に x + (−x) = 0 です。足して 0 にする相手は最初の数によって変わります。
"

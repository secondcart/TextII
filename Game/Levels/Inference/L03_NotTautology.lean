import Game.Topics.Inference

World "Inference"
Level 3
Title "含意は一般には恒真式ではない"

Introduction "
すべての P、Q について P → Q が成立するわけではありません。反例となる真理値の組合せを選び、全称命題を否定します。`True.intro` は命題 True の証明です。
"

/-- 含意は一般には恒真式ではない。 -/
Statement : ¬ (∀ P Q : Prop, P → Q) := by
  Hint (strict := true) "どんな命題からどんな命題でも従うと仮定し、最も単純な反例を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前提を真、結論を偽にすると、仮定から矛盾を導けます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h} True False`"
  apply h True False
  Hint (strict := true) "残った前提は真という命題です。これにはいつでも証明があります。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro

NewTheorem True.intro

Conclusion "
### 証明を振り返る
P に真、Q に偽を入れると、P の証明はあるのに Q は導けません。この一例で、どんな P と Q を選んでも P → Q が成り立つという主張は崩れます。
"

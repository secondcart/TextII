import Game.Topics.Sets

World "Sets"
Level 9
Title "部分集合の推移性"

Introduction "
A の任意の元は B に属し、B の任意の元は C に属します。第5回第9問で学んだ前件肯定を二回使います。
"

/-- 部分集合の推移性。 -/
Statement {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Hint "A に属する任意の元を固定し、同じ元を C まで追いましょう。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "A から B への包含を使い、この元が B にも入ることを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxB : {x} ∈ {B} := {hAB} {hx}`"
  have hxB : x ∈ B := hAB hx
  Hint "B から C への包含を使えば、必要な条件は B への所属です。"
  Hint (hidden := true) "入力例　`apply {hBC}`"
  apply hBC
  Hint "途中で得た B への所属がその条件を満たします。"
  Hint (hidden := true) "入力例　`exact {hxB}`"
  exact hxB

Conclusion "
### 証明を振り返る
A のどの元もまず B に入り、さらに C に入ります。二つの包含を使う間、同じ元を追い続けることが推移性の理由です。
"

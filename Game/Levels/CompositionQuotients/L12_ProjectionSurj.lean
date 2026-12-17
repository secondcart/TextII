import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 12
Title "商写像は常に全射"

Introduction "
`Quotient.inductionOn` は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。
"

/-- 商写像は常に全射。 -/
Statement {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  Hint "商型の任意の元 q を取ります。"
  Hint (hidden := true) "入力例　`intro q`"
  intro q
  Hint "代表元から作られる場合に帰着します。"
  Hint (hidden := true) "入力例　`refine Quotient.inductionOn {q} ?_`"
  refine Quotient.inductionOn q ?_
  Hint "任意の代表元 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "目標は `∃ a_1, TextII.projection {s} a_1 = ⟦{a}⟧` です。{a} 自身を証人とします。"
  Hint (hidden := true) "入力例　`exact ⟨{a}, rfl⟩`"
  exact ⟨a, rfl⟩

NewTheorem Quotient.inductionOn

Conclusion "
### 証明を振り返る
商集合の各元は何らかの代表元の同値類です。その代表元が商写像による原像になるため、商写像は常に全射です。
"

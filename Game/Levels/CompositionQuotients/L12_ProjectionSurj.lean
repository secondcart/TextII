import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 12
Title "商写像は常に全射"

Introduction "Quotient.inductionOn は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。"

/-- 商写像は常に全射。 -/
Statement {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  Hint "商型の任意の元 q を取ります。"
  intro q
  Hint "`refine Quotient.inductionOn q ?_` で代表元から作られる場合に帰着します。"
  refine Quotient.inductionOn q ?_
  Hint "任意の代表元 a を取ります。"
  intro a
  Hint "a 自身を証人とします。"
  exact ⟨a, rfl⟩

NewTheorem Quotient.inductionOn

Conclusion "任意の商型の元には代表元が存在します。"

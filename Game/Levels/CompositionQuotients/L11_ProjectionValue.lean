import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 11
Title "定義16.3：自然な射影"

Introduction "第11回の Setoid と Quotient を復習します。商写像は各元をその同値類へ送ります。"

/-- 定義16.3：自然な射影。 -/
Statement {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  Hint "projection は Quotient.mk s そのものです。"
  rfl

NewDefinition TextII.projection
NewTheorem TextII.twoToOneNotInjective

Conclusion "商型を教科書の商集合に対応させます。"

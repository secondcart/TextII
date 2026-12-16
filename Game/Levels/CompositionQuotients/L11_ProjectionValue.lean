import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 11
Title "定義16.3：自然な射影"

Introduction "第11回の Setoid と Quotient を復習します。商写像は各元をその同値類へ送ります。"

/-- 定義16.3：自然な射影。 -/
Statement {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  Hint "projection は Quotient.mk s そのものです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.projection
NewTheorem TextII.twoToOneNotInjective

Conclusion "商型を教科書の商集合に対応させます。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 projection は Quotient.mk s そのものです。 Lean：`rfl`"

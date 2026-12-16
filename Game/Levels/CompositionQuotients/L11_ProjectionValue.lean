import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 11
Title "自然な射影"

Introduction "
第11回の Setoid と Quotient を復習します。商写像は各元をその同値類へ送ります。
"

/-- 自然な射影。 -/
Statement {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  Hint (strict := true) "projection は Quotient.mk {s} そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.projection
NewTheorem TextII.twoToOneNotInjective

Conclusion "
### 紙の証明
射影の定義は、代表元 a にその同値類を対応させることです。商型の構成子に a を渡したものと一致します。この段階で代表元を一意に選ぶ必要はありません。
"

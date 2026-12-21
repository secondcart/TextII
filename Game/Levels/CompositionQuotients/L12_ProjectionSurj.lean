import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 12
Title "商写像は常に全射"

Introduction "
第11問の射影で届かない類はあるでしょうか。`Quotient.inductionOn` を使うと、任意の類 q についての命題を、任意の a から作った類 `⟦a⟧` についての命題に帰着できます。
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
  Hint "いま考えている類は、どの元を射影すれば得られますか。"
  Hint (hidden := true) "入力例　`exact ⟨{a}, rfl⟩`"
  exact ⟨a, rfl⟩

NewTheorem Quotient.inductionOn

Conclusion "
### 証明を振り返る
商集合の各元は何らかの代表元の同値類です。その代表元が商写像による原像になるため、商写像は常に全射です。
"

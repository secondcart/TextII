import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 11
Title "自然な射影"

Introduction "
第11回の商型に戻ります。`s : Setoid α` による同値関係を `s.r a b` と書きます。仮定やゴールでは、同じ関係が `s a b` と表示されます。元 a をその類に送る射影 `TextII.projection s` を、商型の構成子でどう書けますか。画面の `⟦a⟧` は `Quotient.mk s a` を表します。
"

/-- 自然な射影。 -/
Statement {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  Hint "射影に代表元を渡したときに使う商型の構成子は何ですか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.projection
NewTheorem TextII.twoToOneNotInjective

Conclusion "
### 紙の証明
射影の定義は、代表元 a にその同値類を対応させることです。商型の構成子に a を渡したものと一致します。この段階で代表元を一意に選ぶ必要はありません。
"

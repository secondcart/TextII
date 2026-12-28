import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 4
Title "可算集合の部分集合"

Introduction "
第3問の写像として、部分集合の元から所属の証明を外す写像を使えますか。`S.Countable` は S を部分型として見たときの可算性です。
"

/-- 可算集合の部分集合。 -/
Statement {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  Hint "第3問の `TextII.countableOfInj` に包含写像とその単射性を渡します。単射性は第17回第19問の `TextII.inclusionInjective` です。"
  Hint (hidden := true) "入力例　`exact TextII.countableOfInj (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

NewDefinition Set.Countable
NewTheorem TextII.countableOfInj

Conclusion "
### 証明を振り返る
`TextII.inclusion S` は S の元を同じ値のまま α に送る単射です。α の番号を変えずに S に引き継げるので、部分集合にも重複のない番号が付きます。
"

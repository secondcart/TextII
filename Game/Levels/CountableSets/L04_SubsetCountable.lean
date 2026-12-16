import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 4
Title "可算集合の部分集合"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

ここで示すのは `S.Countable` です。
"

/-- 可算集合の部分集合。 -/
Statement {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  Hint (strict := true) "第17回の包含写像と前問の単射による可算性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countableOfInj (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

NewDefinition Set.Countable
NewTheorem TextII.countableOfInj

Conclusion "
### 証明を振り返る
全体で使っていた番号を部分集合の元だけに残しても、二つの元が同じ番号を持つことはありません。したがって部分集合も可算です。
"

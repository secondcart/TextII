import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 7
Title "有限集合の要素数"

Introduction "Finset α は有限集合です。Set α とは別の型で、card は要素数を自然数で返します。同じ元を二度列挙しても一度だけ数えます。"

/-- 有限集合の要素数。表示された命題を証明してください。 -/
Statement : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  Hint "具体的な有限集合の要素数は計算できます。 で確認します。"
  Hint (hidden := true) "具体的な有限集合の要素数は計算できます。`decide` で確認します。"
  decide

NewDefinition Finset Finset.card

Conclusion "Set は一般の集合、Finset は有限集合を扱うための型です。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"

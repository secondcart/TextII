import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 22
Title "対角線による番号付けの例"

Introduction "対角線による番号付けの例。各段階で仮定とゴールの対応を確認しましょう。"

/-- 対角線による番号付けの例。 -/
Statement : TextII.diagCode (1, 2) = 7 := by
  Hint "対角線の和は3、三角数は6なので第一成分を足して7になります。"
  rfl

NewDefinition TextII.diagCode
NewTheorem TextII.triMono

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"

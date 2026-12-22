import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 22
Title "対角線による番号付けの例"

Introduction "
組 (a, b) を成分の和 s が等しい対角線に集め、第一成分が小さい順に読みます。開始番号 `T(s)` から何個進めば (1, 2) に着きますか。
"

/-- 対角線による番号付けの例。 -/
Statement : TextII.diagCode (1, 2) = 7 := by
  Hint "二成分の和で開始番号を決め、そこに第一成分を加えた値を確かめます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.diagCode
NewTheorem TextII.triMono

Conclusion "
### 証明を振り返る
和が 3 の対角線は `T(3) = 6` から始まります。先頭 (0, 3) の次が (1, 2) なので、番号は 7 です。一般に `TextII.diagCode (a, b) = TextII.tri (a + b) + a` となります。
"

import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 22
Title "対角線による番号付けの例"

Introduction "
組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。
"

/-- 対角線による番号付けの例。 -/
Statement : TextII.diagCode (1, 2) = 7 := by
  Hint (strict := true) "対角線の和は3、三角数は6なので第一成分を足して7になります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.diagCode
NewTheorem TextII.triMono

Conclusion "
### 証明を振り返る
(1, 2) は成分の和が 3 の対角線にあります。開始番号は第 3 三角数の 6、そこから第一成分の 1 だけ進むので番号は 7 です。
"

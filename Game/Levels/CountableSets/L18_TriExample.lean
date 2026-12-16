import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 18
Title "三角数の計算"

Introduction "
三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。
"

/-- 三角数の計算。 -/
Statement : TextII.tri 4 = 10 := by
  Hint (strict := true) "再帰定義を4から0まで展開すると10になります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.tri
NewTheorem TextII.integersCountablyInfinite

Conclusion "
### 証明を振り返る
第 4 三角数は 1 + 2 + 3 + 4 = 10 です。格子点を対角線ごとに並べるとき、三角数はそれまでに使った番号の個数を表します。
"

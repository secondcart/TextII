import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 18
Title "三角数の計算"

Introduction "
自然数の組を、成分の和が小さい順に並べたいと思います。長さが 1、2、3、4 の列を順に置くと、次の列は何番から始まるでしょうか。最初の番号は 0 です。
"

/-- 三角数の計算。 -/
Statement : TextII.tri 4 = 10 := by
  Hint "初期値から順に足した結果と、右辺の数を比べましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.tri
NewTheorem TextII.integersCountablyInfinite

Conclusion "
### 証明を振り返る
三角数 `TextII.tri n` は 1 から n までの和で、初期値は 0 です。4 列の点の総数は 10 なので、0 から 9 までを使い、次は 10 番から始まります。
"

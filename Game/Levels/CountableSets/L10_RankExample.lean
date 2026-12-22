import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 10
Title "整数の番号付けの具体例"

Introduction "
第9問の番号を `Int.toNat` で自然数に直します。入力が −2 なら、どちらの式を使うでしょうか。計算してから Lean の判定と比べましょう。
"

/-- 整数の番号付けの具体例。 -/
Statement : TextII.intRank (-2) = 4 := by
  Hint "入力の符号を確かめたら、具体的な数の等式を判定しましょう。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewDefinition TextII.intRank
NewTheorem TextII.intRankNonneg

Conclusion "
### 証明を振り返る
−2 は 0 以下なので、番号は `−2 × (−2) = 4` です。具体的な等式は `decide` で確かめられます。ここで計算しているのは整数から番号への向きです。
"

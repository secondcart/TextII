import Game.Doc.CoreObjects
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 19
Title "半開区間の正の元を半分にする"

Introduction "
`(0, 1]` の中で点を左に動かしたいとき、どの点から出発しても半分にすれば区間に残るでしょうか。

`Set.Ioc 0 1` は左端を除き、右端を含む区間です。
"

/-- 半開区間の正の元を半分にする。 -/
Statement (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  Hint "開いた左端と閉じた右端で、不等号がどう違うかに注意して分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{hm}.1` から、半分にしても左端より大きいと示します。"
  Hint (hidden := true) "入力例　`linarith [{hm}.1]`"
  linarith [hm.1]
  Hint "`{hm}.2` を使い、右端を越えないと示します。"
  Hint (hidden := true) "入力例　`linarith [{hm}.2]`"
  linarith [hm.2]

NewDefinition Set.Ioc
NewTheorem TextII.positiveHalfMem
DisabledTheorem TextII.positiveHalfMem

Conclusion "
### 証明を振り返る
`0 < m ≤ 1` から `0 < m / 2 ≤ 1` が分かります。左端が開いているので、下側では正であるところまで示す必要があります。
"

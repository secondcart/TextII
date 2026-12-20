import Game.Topics.Relations

World "Relations"
Level 22
Title "差が偶数となる関係：成立"

Introduction "
`TextII.evenDiff a b` は、`a - b = 2 * k` となる整数 k があるという意味です。差を取る順序に注意して、二つの奇数の例を調べましょう。
"

/-- 差が偶数となる関係：成立。 -/
Statement : TextII.evenDiff 1 3 := by
  Hint "関係の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint "1 から 3 を引いた差は 2 の何倍でしょうか。引く順序に注意しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint "数値計算で等式を証明します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.evenDiff
NewTheorem TextII.dvdRelNotAntisymm

Conclusion "
### 証明を振り返る
1 − 3 = −2 は 2 の整数倍です。差が負でも偶数であれば、この二つの整数は関係します。
"

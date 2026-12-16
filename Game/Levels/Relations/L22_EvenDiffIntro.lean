import Game.Topics.Relations

World "Relations"
Level 22
Title "差が偶数となる関係：成立"

Introduction "
evenDiff a b は a-b = 2*k となる整数 k が存在することです。1 と 3 はどちらも奇数です。
"

/-- 差が偶数となる関係：成立。 -/
Statement : TextII.evenDiff 1 3 := by
  Hint (strict := true) "関係の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint (strict := true) "1-3 = -2 なので証人として -1 を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint (strict := true) "数値計算で等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.evenDiff
NewTheorem TextII.dvdRelNotAntisymm

Conclusion "
### 証明を振り返る
1 − 3 = −2 は 2 の整数倍です。差が負でも偶数であれば、この二つの整数は関係します。
"

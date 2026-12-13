import Game.Topics.Relations

World "Relations"
Level 22
Title "差が偶数となる関係：成立"

Introduction "evenDiff a b は a-b = 2*k となる整数 k が存在することです。1 と 3 はどちらも奇数です。"

/-- 差が偶数となる関係：成立。表示された命題を証明してください。 -/
Statement : TextII.evenDiff 1 3 := by
  Hint "関係の定義を展開します。"
  unfold TextII.evenDiff
  Hint "1-3 = -2 なので証人として -1 を与えます。"
  refine ⟨-1, ?_⟩
  Hint "数値計算で等式を証明します。"
  norm_num

NewDefinition TextII.evenDiff
NewTheorem TextII.dvdRelNotAntisymm

Conclusion "差が偶数になることを具体的な証人で確認しました。"

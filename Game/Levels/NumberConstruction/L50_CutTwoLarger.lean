import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 50
Title "2未満の集合に最大元がない"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

一般の有理数の切断の結果を使います。
"

/-- 2未満の集合に最大元がない。 -/
Statement : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  Hint (strict := true) "一般の有理数の切断の結果を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.rationalCutLarger 2`"
  exact TextII.rationalCutLarger 2

NewTheorem TextII.rationalCutIsCut

Conclusion "
### 紙の証明
2 より小さい有理数 x を一つ取る。x と 2 の中点 (x+2)/2 も有理数であり、x より大きく 2 より小さい。どの候補もこのように更新できるから最大元はない。
"

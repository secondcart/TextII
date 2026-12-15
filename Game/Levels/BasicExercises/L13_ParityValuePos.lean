import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 13
Title "演習28.6-A：番号が正である"

Introduction "教科書の自然数は1から始まります。falseを0、trueを1とみなします。"

/-- 演習28.6-A：番号が正である。 -/
Statement (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  Hint "ビットの二通りを考えます。"
  cases b
  Hint "falseの場合の定義を展開します。"
  change 0 < 2 * n - 1
  Hint "nの正値性から従います。"
  omega
  Hint "trueの場合の定義を展開します。"
  change 0 < 2 * n
  Hint "nの正値性から従います。"
  omega

NewDefinition TextII.parityValue
NewTheorem TextII.reviewClassEqIff

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 19
Title "最小元の候補を半分にする"

Introduction "
整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

ここで示すのは `m / 2 ∈ Ioc 0 1` です。
"

/-- 最小元の候補を半分にする。 -/
Statement (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  Hint (strict := true) "二つの不等式に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "半分にしても正です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hm}.1]`"
  linarith [hm.1]
  Hint (strict := true) "半分にしても1以下です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hm}.2]`"
  linarith [hm.2]

NewTheorem TextII.intNotWellOrdered

Conclusion "
### 証明を振り返る
0 より大きく 1 以下の m を半分にすると、やはり正で 1 以下です。しかも m より小さいため、この区間では最小元の候補が必ず退けられます。
"

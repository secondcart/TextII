import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 21
Title "閉区間の中で正の元を半分にする"

Introduction "
整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

途中で `0 ≤ ↑m ∧ ↑m ≤ 1` が分かると、どの条件に使えるでしょうか。
"

/-- 閉区間の中で正の元を半分にする。 -/
Statement (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  Hint (strict := true) "部分型の元が閉区間に属する証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hbound : (0 : ℝ) ≤ {m}.val ∧ {m}.val ≤ 1 := {m}.property`"
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  Hint (strict := true) "二つの不等式に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "半分は非負です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hm}]`"
  linarith [hm]
  Hint (strict := true) "半分は1以下です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hbound}.2]`"
  linarith [hbound.2]

NewTheorem TextII.positiveIntervalNoLeast

Conclusion "
### 証明を振り返る
閉区間でも正の点を半分にすれば、区間内のより小さい点が得られます。左端の 0 だけはこの方法で小さくできません。
"

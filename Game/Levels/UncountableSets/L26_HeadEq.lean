import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 26
Title "値が等しければ先頭が等しい"

Introduction "値が等しければ先頭が等しい。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 値が等しければ先頭が等しい。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  Hint "先頭をそれぞれ false または true の場合に分けます。"
  cases ha : a 0 <;> cases hb : b 0
  Hint "両方 false の場合は同じ値です。"
  rfl
  Hint "false と true の場合は先ほどの不一致に矛盾します。"
  exact False.elim (TextII.headMixed a b ha hb h)
  Hint "true と false の場合は順序を入れ替えて矛盾を導きます。"
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  Hint "両方 true の場合も等しいです。"
  rfl

NewTheorem TextII.headMixed

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 26
Title "値が等しければ先頭が等しい"

Introduction "
三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

ここで示すのは `a 0 = b 0` です。
"

/-- 値が等しければ先頭が等しい。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  Hint (strict := true) "先頭をそれぞれ false または true の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`cases ha : {a} 0 <;> cases hb : {b} 0`"
  cases ha : a 0 <;> cases hb : b 0
  Hint (strict := true) "両方 false の場合は同じ値です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "false と true の場合は先ほどの不一致に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.headMixed {a} {b} {ha} {hb} {h})`"
  exact False.elim (TextII.headMixed a b ha hb h)
  Hint (strict := true) "true と false の場合は順序を入れ替えて矛盾を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.headMixed {b} {a} {hb} {ha} {h}.symm)`"
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  Hint (strict := true) "両方 true の場合も等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.headMixed

Conclusion "
### 証明を振り返る
先頭が違えば値の範囲が離れます。したがって値の等しい二列は、少なくとも最初の成分が一致しています。
"

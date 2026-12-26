import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 26
Title "値が等しければ先頭が等しい"

Introduction "
三進級数の値が等しい二列について、まずどの位置の一致を読み取れますか。

先頭の組合せは四つです。第25問にそのまま当てはまる場合と、二列を入れ替えて使う場合があります。
"

/-- 値が等しければ先頭が等しい。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  Hint "先頭をそれぞれ `false` または `true` の場合に分けます。"
  Hint (hidden := true) "入力例　`cases ha : {a} 0 <;> cases hb : {b} 0`"
  cases ha : a 0 <;> cases hb : b 0
  Hint "両方 `false` の場合は同じ値です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "`false` と `true` の場合は先ほどの不一致に矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.headMixed {a} {b} {ha} {hb} {h})`"
  exact False.elim (TextII.headMixed a b ha hb h)
  Hint "`true` と `false` の場合は順序を入れ替えて矛盾を導きます。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.headMixed {b} {a} {hb} {ha} {h}.symm)`"
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  Hint "両方 `true` の場合も等しいです。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.headMixed

Conclusion "
### 証明を振り返る
先頭が違う二通りの場合には、第25問から値も違うことになり、仮定と矛盾します。残る二通りでは先頭が一致します。ここで調べたのは `Bool` の二つの値です。
"

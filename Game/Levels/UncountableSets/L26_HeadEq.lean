import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 26
Title "値が等しければ先頭が等しい"

Introduction "値が等しければ先頭が等しい。\n\nこの問題の最初の方針：ゴールの形を確認する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 値が等しければ先頭が等しい。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  Hint "先頭をそれぞれ false または true の場合に分けます。"
  Hint (hidden := true) "入力例：`cases ha : a 0 <;> cases hb : b 0`。変数名は画面に合わせてください。"
  cases ha : a 0 <;> cases hb : b 0
  Hint "両方 false の場合は同じ値です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "false と true の場合は先ほどの不一致に矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.headMixed a b ha hb h)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.headMixed a b ha hb h)
  Hint "true と false の場合は順序を入れ替えて矛盾を導きます。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.headMixed b a hb ha h.symm)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  Hint "両方 true の場合も等しいです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.headMixed

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 先頭をそれぞれ false または true の場合に分けます。 Lean：`cases ha : a 0 <;> cases hb : b 0`\n2. 両辺が定義上等しいことを確認する。 両方 false の場合は同じ値です。 Lean：`rfl`\n3. 得られた証明を現在の結論に適用する。 false と true の場合は先ほどの不一致に矛盾します。 Lean：`exact False.elim (TextII.headMixed a b ha hb h)`\n4. 得られた証明を現在の結論に適用する。 true と false の場合は順序を入れ替えて矛盾を導きます。 Lean：`exact False.elim (TextII.headMixed b a hb ha h.symm)`\n5. 両辺が定義上等しいことを確認する。 両方 true の場合も等しいです。 Lean：`rfl`"

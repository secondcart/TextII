import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 41
Title "再帰規則だけで 2 + 2 = 4 を計算する"

Introduction "
第39・40問の規則を、第二引数が 2 のところからどの順番で使いますか。

ここでは `rfl`、`decide`、`norm_num`、`omega`、`simp` を使わずに、`rw` のリストに再帰規則を使う順に並べてください。
"

/-- 再帰規則だけで 2 + 2 = 4 を計算する。 -/
Statement : TextII.addRec 2 2 = 4 := by
  Hint "第二引数から後者を一つずつ外し、0 になったところで初期値の規則を使います。"
  Hint (hidden := true) "入力例　`rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]`"
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

NewTheorem TextII.twoPlusTwo
DisabledTheorem TextII.twoPlusTwo
DisabledTactic rfl decide norm_num omega simp

Conclusion "
### 紙の証明
2 に 2 を加えた数は、2 に 1 を加えた数の後者です。さらに、2 に 1 を加えた数は、2 に 0 を加えた数の後者です。0 を加えると 2 に戻るので、その後者を二度取って 4 を得ます。
"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 14
Title "明示的な選択：閉区間の中点"

Introduction "
候補の中から一つを指定する規則が書ければ、その規則が本当に候補を返すことを確かめるだけで選択関数を作れます。

ここで示すのは `(a + b) / 2 ∈ Icc a b` です。
"

/-- 明示的な選択：閉区間の中点。 -/
Statement (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  Hint (strict := true) "両側の不等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左端以上であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "右端以下であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.natHasLeast

Conclusion "
### 証明を振り返る
a ≤ b なら中点は a 以上 b 以下です。a = b の場合も同じ式が使えるので、閉区間の端点から一つの元を一様に選べます。
"

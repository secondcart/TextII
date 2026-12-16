import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 9
Title "二つの元から作る部分集合の個数"

Introduction "
1 と 2 のそれぞれを入れるか入れないかで四通りになります。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。
"

/-- 二つの元から作る部分集合の個数。 -/
Statement : TextII.two.powerset.card = 4 := by
  Hint (strict := true) "二つの元について、それぞれ入れるかどうかを選びます。四つの組合せを計算で確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 証明を振り返る
二つの元ごとに「選ぶ」「選ばない」の二通りがあります。各部分集合が一通りに数えられるので、個数は 2 × 2 = 4 です。
"

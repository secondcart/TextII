import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 28
Title "B の冪集合の要素数"

Introduction "
二つの元を持つ B の冪集合には 2^2 = 4 個の部分集合が含まれます。

式を整理して `2 ^ TextII.exerciseB.card = 4` という形で考えてみましょう。
"

/-- B の冪集合の要素数。 -/
Statement : TextII.exerciseB.powerset.card = 4 := by
  Hint (strict := true) "まず冪集合の要素数を、元の集合の要素数を指数とする 2 のべきに直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.powersetCard]`"
  rw [TextII.powersetCard]
  Hint (strict := true) "重複を除いた元の数を数え、数値の等式を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 紙の証明
B は二つの異なる元をもちます。冪集合の個数の公式を使うと 2² = 4 です。全候補を列挙しなくても、各元の採否で個数を確かめられました。
"

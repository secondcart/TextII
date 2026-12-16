import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 22
Title "三つの元の冪集合の要素数"

Introduction "
部分集合を要素数ごとに分類すると 1+3+3+1=8 個です。

式を整理して `2 ^ TextII.letters.card = 8` という形で考えてみましょう。
"

/-- 三つの元の冪集合の要素数。 -/
Statement : TextII.letters.powerset.card = 8 := by
  Hint (strict := true) "まず冪集合の要素数を、元の集合の要素数を指数とする 2 のべきに直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.powersetCard]`"
  rw [TextII.powersetCard]
  Hint (strict := true) "重複を除いた元の数を数え、数値の等式を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 紙の証明
a, b, c は相異なるので元の個数は 3 です。各元に対して入れる・入れないの二通りがあります。したがって冪集合の要素数は 2³ = 8 です。
"

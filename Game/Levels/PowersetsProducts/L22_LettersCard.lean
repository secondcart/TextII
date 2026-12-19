import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 22
Title "三元の有限集合に冪集合の公式を適用する"

Introduction "
元の並び方や具体的な値は知らず、集合 A の要素数が 3 という情報だけが与えられています。部分集合を全部列挙するのではなく、第10問で得た公式と要素数の仮定を組み合わせます。
"

/-- 三元の有限集合に冪集合の公式を適用する。 -/
Statement {α : Type*} (A : Finset α) (hA : A.card = 3) : A.powerset.card = 8 := by
  Hint "冪集合の要素数を、元の集合の要素数を指数とする 2 のべきに書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.powersetCard]`"
  rw [TextII.powersetCard]
  Hint "与えられた要素数の等式を指数の部分に代入します。"
  Hint (hidden := true) "入力例　`rw [{hA}]`"
  rw [hA]
  Hint "具体的なべきの数値を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 紙の証明
A の元は具体的に分からなくても、要素数が 3 と分かれば、冪集合の要素数は 2³ = 8 と求められます。
"

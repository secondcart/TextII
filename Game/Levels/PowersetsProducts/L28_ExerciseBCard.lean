import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 28
Title "冪集合と直積の公式を組み合わせる"

Introduction "
要素数が 3 と 2 の有限集合から、それぞれ一つの部分集合を選ぶ場合を考えます。二つの冪集合の直積の個数は、元の集合を列挙せずに、二つの公式を組み合わせて求められます。
"

/-- 冪集合と直積の公式を組み合わせる。 -/
Statement {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A.powerset ×ˢ B.powerset).card = 32 := by
  Hint "外側の直積について、二つの冪集合の要素数の積に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.card_product]`"
  rw [Finset.card_product]
  Hint "積の両因子に冪集合の要素数の公式を適用します。同じ定理を二度使います。"
  Hint (hidden := true) "入力例　`rw [TextII.powersetCard, TextII.powersetCard]`"
  rw [TextII.powersetCard, TextII.powersetCard]
  Hint "もとの有限集合についての要素数の仮定を二つの指数に代入します。"
  Hint (hidden := true) "入力例　`rw [{hA}, {hB}]`"
  rw [hA, hB]
  Hint "残った自然数のべきと積を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 紙の証明
A の部分集合は 2³ = 8 通り、B の部分集合は 2² = 4 通りです。一つずつ選ぶ順序対は積の法則から 8 × 4 = 32 通りになります。
"

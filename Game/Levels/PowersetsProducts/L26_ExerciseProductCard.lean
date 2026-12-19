import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 26
Title "直積の公式を要素数の仮定に適用する"

Introduction "
今度は具体的な元を指定せず、二つの有限集合の要素数だけを仮定します。`A ×ˢ B` の記法なら、第20問の公式でその要素数を直接書き換えられます。
"

/-- 直積の公式を要素数の仮定に適用する。 -/
Statement {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A ×ˢ B).card = 6 := by
  Hint "直積の要素数の公式で、両集合の要素数の積に変えます。"
  Hint (hidden := true) "入力例　`rw [Finset.card_product]`"
  rw [Finset.card_product]
  Hint "積に現れる二つの要素数を、それぞれ与えられた等式で置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hA}, {hB}]`"
  rw [hA, hB]

Conclusion "
### 紙の証明
第一成分の選び方は三通り、第二成分の選び方は二通りです。直積の公式で要素数の積に直せば、具体的な元を知らなくても 3 × 2 = 6 と求められます。
"

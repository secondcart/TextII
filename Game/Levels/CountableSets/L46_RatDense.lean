import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 46
Title "有理数の稠密性"

Introduction "
有理数には自然数の番号が付くのに、大小の順に見たとき「すぐ次」の有理数はあるでしょうか。任意の二つの異なる有理数の間に、もう一つ見つけてください。
"

/-- 有理数の稠密性。 -/
Statement (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  Hint "{a} から {b} までの差のうち、一部分だけ進むには、どんな有理数を足せばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨({a} + {b}) / 2, ?_, ?_⟩`"
  refine ⟨(a + b) / 2, ?_, ?_⟩
  Hint "選んだ数が左端より大きいことを、仮定の不等式から示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "右端より小さいことも、同じ仮定から確かめます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.rationalsCountablyInfinite

Conclusion "
### 証明を振り返る
a < b のとき、例えば和を 2 で割った数を選ぶと、両端からの距離はともに (b − a)/2 で正です。中点のほかに、a から b に向かって 1/3 だけ進んだ有理数も両者の間にあります。可算性は番号の存在、ここでの稠密性は大小の間に別の元があることです。
"

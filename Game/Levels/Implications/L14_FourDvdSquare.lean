import Game.Topics.Implications

World "Implications"
Level 14
Title "十分条件の証明"

Introduction "
「`n` が 4 の倍数であること」は「`n²` が 4 の倍数であること」の十分条件でしょうか。十分性を示すため、`n` が 4 の倍数だと仮定して平方を調べます。
"

/-- 十分条件の証明。 -/
Statement (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  Hint "n が 4 の倍数であると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "n = 4k となる整数 k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "n² は 16k² です。4 と何を掛けるとこの値になるでしょうか？"
  Hint (hidden := true) "入力例　`use 4 * {k} ^ 2`"
  use 4 * k ^ 2
  Hint "n に 4k を代入し、選んだ商で合うか確かめます。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "左の二乗と右の積の両方を展開すれば 16k² です。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
`4 ∣ n` ならば、ある整数 `k` について `n = 4k` と書けます。両辺を二乗すると `n² = 16k² = 4(4k²)` です。したがって `4 ∣ n ^ 2` が成り立ちます。

### 紙で考える課題
`4 ∣ n → 4 ∣ n ^ 2` を「十分条件」と「必要条件」をそれぞれ使って二通りに読みましょう。同じ向きの矢印になることを確かめてください。
"

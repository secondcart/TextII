import Game.Topics.Implications

World "Implications"
Level 14
Title "十分条件の証明"

Introduction "
n が4の倍数であることは、n² が4の倍数となるための十分条件でしょうか。十分性を示すため、条件を仮定して結論を導きます。
"

/-- 十分条件の証明。 -/
Statement (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  Hint (strict := true) "n が 4 の倍数であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "n = 4k となる整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "n² は 16k² です。4 と何を掛けるとこの値になるでしょうか？"
  Hint (hidden := true) (strict := true) "入力例　`use 4 * {k} ^ 2`"
  use 4 * k ^ 2
  Hint (strict := true) "n に 4k を代入し、選んだ商で合うか確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "左の二乗と右の積の両方を展開すれば 16k² です。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
4 が n を割り切るなら整数 k があって n = 4k です。両辺を二乗すれば n² = 4(4k²) と書けます。よって 4 は n² も割り切ります。
"

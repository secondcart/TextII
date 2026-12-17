import Game.Topics.Implications

World "Implications"
Level 16
Title "必要十分条件"

Introduction "
`n²` が 4 の倍数になる整数 `n` を、平方を使わずに特徴づけましょう。候補は「`n` が偶数」です。順方向は平方を計算し、逆方向は第7問と第13問の定理を組み合わせます。
"

/-- 必要十分条件。 -/
Statement (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  Hint "偶数なら二乗が 4 の倍数になる向きと、そこから偶数に戻す向きを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "順方向では n が偶数だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "仮定を、2 で割った商を取り出せる形に直します。"
  Hint (hidden := true) "入力例　`rw [even_iff_two_dvd] at {h}`"
  rw [even_iff_two_dvd] at h
  Hint "その商を k とすれば n = 2k と書けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "二乗は 4k² なので、4 で割った商は k² です。"
  Hint (hidden := true) "入力例　`use {k} ^ 2`"
  use k ^ 2
  Hint "元の n を 2 と商の積に置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "二乗を積に分配すると、4 が因子に現れます。"
  Hint (hidden := true) "入力例　`ring`"
  ring
  Hint "逆向きでは 4 が n² を割り切ると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "第13問で、平方が偶数なら元の整数も偶数だと示しました。まず `n²` の偶数性に戻しましょう。"
  Hint (hidden := true) "入力例　`apply TextII.evenOfSquare {n}`"
  apply TextII.evenOfSquare n
  Hint "4 の倍数なら偶数です。この事実を n² に適用します。"
  Hint (hidden := true) "入力例　`apply TextII.evenOfFour ({n} ^ 2)`"
  apply TextII.evenOfFour (n ^ 2)
  Hint "残った割り切れる条件は、逆向きの最初の仮定です。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.evenOfSquare

Conclusion "
### 紙の証明
`n` が偶数なら `n = 2k` と書けるので、`n² = 4k²` は 4 の倍数です。

逆に `n²` が 4 の倍数なら、第7問より `n²` は偶数です。第13問より `n` も偶数です。これで両方向が示せました。

紙の証明の逆方向では、第7問、第13問の順に推論します。`apply` でゴールからたどると、`TextII.evenOfSquare`、`TextII.evenOfFour` の順になります。

### 紙で考える課題
「`n` が偶数であること」と「`n²` が 4 の倍数であること」の関係を、「必要十分条件」を使って述べましょう。`n` が偶数であることの必要性を示すのは、`↔` のどちらの向きですか。
"

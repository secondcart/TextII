import Game.Topics.Implications

World "Implications"
Level 16
Title "必要十分条件"

Introduction "
今度は n が偶数であることが n² が4の倍数であるための必要十分条件となることを示します。順方向は具体的な証人、逆方向は二つの証明済みの定理を組み合わせます。
"

/-- 必要十分条件。 -/
Statement (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  Hint (strict := true) "偶数なら二乗が 4 の倍数になる向きと、そこから偶数に戻す向きを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "順方向では n が偶数だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "仮定を、2 で割った商を取り出せる形に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [even_iff_two_dvd] at {h}`"
  rw [even_iff_two_dvd] at h
  Hint (strict := true) "その商を k とすれば n = 2k と書けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "二乗は 4k² なので、4 で割った商は k² です。"
  Hint (hidden := true) (strict := true) "入力例　`use {k} ^ 2`"
  use k ^ 2
  Hint (strict := true) "元の n を 2 と商の積に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "二乗を積に分配すると、4 が因子に現れます。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring
  Hint (strict := true) "逆向きでは 4 が n² を割り切ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二乗が偶数なら元も偶数になる定理が使えます。まず n² の偶数性が必要です。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.evenOfSquare {n}`"
  apply TextII.evenOfSquare n
  Hint (strict := true) "4 の倍数なら偶数です。この事実を n² に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.evenOfFour ({n} ^ 2)`"
  apply TextII.evenOfFour (n ^ 2)
  Hint (strict := true) "残った割り切れる条件は、逆向きの最初の仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.evenOfSquare

Conclusion "
### 紙の証明
n = 2k なら n² = 4k² です。逆に n² が 4 の倍数ならそれは偶数です。平方が偶数なら元も偶数であることを使い、両方向が示せました。

逆方向の推論は 4 ∣ n² → Even (n²) → Even n です。`apply` でこの流れを逆にたどりました。偶数であることは必要条件でも十分条件でもあります。
"

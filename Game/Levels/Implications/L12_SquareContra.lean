import Game.Topics.Implications

World "Implications"
Level 12
Title "「偶数の平方は偶数」とその対偶"

Introduction "
元の命題を「`n` が偶数ならば `n²` は偶数」とします。今回はその対偶「`n²` が偶数でなければ `n` は偶数ではない」がゴールです。

第11問と同じように、`TextII.contraIff` の順方向を使って元の命題に戻しましょう。`n` を整数の二倍と書けば、平方の偶数性を計算で確かめられます。
"

/-- 「偶数の平方は偶数」とその対偶。 -/
Statement (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  Hint "元の含意 `Even n → Even (n ^ 2)` を示せば、その対偶が得られます。`.mp` を使いましょう。"
  Hint (hidden := true) "入力例　`apply (TextII.contraIff (Even {n}) (Even ({n} ^ 2))).mp`"
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  Hint "前提と結論の偶数性を、ともに 2 で割り切れるという条件にします。"
  Hint (hidden := true) "入力例　`rw [even_iff_two_dvd, even_iff_two_dvd]`"
  rw [even_iff_two_dvd, even_iff_two_dvd]
  Hint "まず 2 が n を割り切ると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "n を 2k と書くための整数 k を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "二乗すると 4k² です。2 で割ったときの商を選びます。"
  Hint (hidden := true) "入力例　`use 2 * {k} ^ 2`"
  use 2 * k ^ 2
  Hint "n のところに、仮定から得た 2k を代入します。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "二乗を展開して、選んだ商の二倍になることを確認します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
`n` が偶数なら、ある整数 `k` を使って `n = 2k` と書けます。すると `n² = 4k² = 2(2k²)` なので、`n²` も偶数です。

これで元の命題が示せました。したがって、`n²` が偶数でないときに `n` が偶数であることはあり得ません。これが今回のゴールである対偶です。
"

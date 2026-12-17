import Game.Topics.Implications

World "Implications"
Level 13
Title "逆を対偶で示す　平方が偶数なら元も偶数"

Introduction "
第12問で「`n` が偶数ならば `n²` は偶数」を示しました。その逆「`n²` が偶数ならば `n` は偶数」も成り立つでしょうか。

この逆の対偶は「`n` が偶数でなければ `n²` も偶数ではない」です。整数が偶数でないことを `Int.not_even_iff_odd` で奇数であることに書き換えると、奇数の平方を調べる問題になります。
"

/-- 逆を対偶で示す　平方が偶数なら元も偶数。 -/
Statement (n : ℤ) : Even (n ^ 2) → Even n := by
  Hint "今回は、対偶を証明してから目的の含意を得ます。`TextII.contraIff` の逆方向 `.mpr` を使いましょう。"
  Hint (hidden := true) "入力例　`apply (TextII.contraIff (Even ({n} ^ 2)) (Even {n})).mpr`"
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  Hint "整数では、偶数でないことは奇数であることです。前提と結論を両方直します。"
  Hint (hidden := true) "入力例　`rw [Int.not_even_iff_odd, Int.not_even_iff_odd]`"
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  Hint "n が奇数であると仮定して、その二乗を調べます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "n を 2k + 1 と書いたときの整数 k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "二乗を展開して定数項 1 を除くと 4k² + 4k です。これを 2 で割った整数を選びます。"
  Hint (hidden := true) "入力例　`use 2 * {k} ^ 2 + 2 * {k}`"
  use 2 * k ^ 2 + 2 * k
  Hint "二乗の中の n を、奇数であることを表す式に置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "括弧を展開し、両辺で二次の項、一次の項、定数項が一致することを確かめます。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem Int.not_even_iff_odd Int.odd_iff

Conclusion "
### 紙の証明
`n` が奇数なら、ある整数 `k` について `n = 2k + 1` と書けます。平方を展開すると `n² = 2(2k² + 2k) + 1` です。したがって `n²` も奇数です。対偶から、平方が偶数なら元の整数も偶数だと分かります。

`Int.odd_iff` を使えば、奇数であることを `n % 2 = 1` とも表せます。ここでは平方を展開するため、`2k + 1` という形を使いました。
"

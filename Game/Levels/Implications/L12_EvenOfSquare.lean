import Game.Topics.Implications

World "Implications"
Level 12
Title "逆を対偶で証明する"

Introduction "
「n が偶数なら n² は偶数」の逆は真でしょうか。今回は逆の対偶「n が偶数でなければ n² も偶数でない」を示します。整数について偶数でないことは奇数であることと同値です。
"

/-- 逆を対偶で証明する。 -/
Statement (n : ℤ) : Even (n ^ 2) → Even n := by
  Hint (strict := true) "二乗から元の数に戻る代わりに、対偶で n の偶奇から二乗の偶奇を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.contraIff (Even ({n} ^ 2)) (Even {n})).mpr`"
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  Hint (strict := true) "整数では、偶数でないことは奇数であることです。前提と結論を両方直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Int.not_even_iff_odd, Int.not_even_iff_odd]`"
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  Hint (strict := true) "n が奇数であると仮定して、その二乗を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "n を 2k + 1 と書いたときの整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "二乗を展開して定数項 1 を除くと 4k² + 4k です。これを 2 で割った整数を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`use 2 * {k} ^ 2 + 2 * {k}`"
  use 2 * k ^ 2 + 2 * k
  Hint (strict := true) "二乗の中の n を、奇数であることを表す式に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "括弧を展開し、両辺で二次の項、一次の項、定数項が一致することを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem Int.not_even_iff_odd

Conclusion "
### 紙の証明
n が奇数なら n = 2k+1 と書け、平方は 2(2k²+2k)+1 で奇数です。したがって平方が偶数なら元の整数も偶数です。対偶を使うと、偶数性についての逆向きの推論ができます。
"

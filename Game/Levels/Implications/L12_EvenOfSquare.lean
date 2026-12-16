import Game.Topics.Implications

World "Implications"
Level 12
Title "演習3.6(1)：逆を対偶で証明する"

Introduction "
「n が偶数なら n² は偶数」の逆は真でしょうか。今回は逆の対偶「n が偶数でなければ n² も偶数でない」を示します。整数について偶数でないことは奇数であることと同値です。
"

/-- 演習3.6(1)：逆を対偶で証明する。表示された命題を証明してください。 -/
Statement (n : ℤ) : Even (n ^ 2) → Even n := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr` で逆の対偶に変更します。"
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Int.not_even_iff_odd, Int.not_even_iff_odd]` で両側の偶数の否定を奇数に変えます。"
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で n が奇数であると仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨k, hk⟩` で n = 2*k+1 の証人を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "平方は 2*(2*k^2+2*k)+1 です。 を使います。"
  Hint (hidden := true) "平方は 2*(2*k^2+2*k)+1 です。`use 2 * {k} ^ 2 + 2 * {k}` を使います。"
  use 2 * k ^ 2 + 2 * k
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "環の演算規則で多項式の等式を確認する。"
  Hint (hidden := true) "`ring` で等式を証明します。"
  ring

NewTheorem Int.not_even_iff_odd

Conclusion "
逆が真であることは独立に証明する必要があります。奇数 n = 2k+1 の平方は 2(2k²+2k)+1 です。この定理を TextII.evenOfSquare として再利用します。
"

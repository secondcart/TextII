import Game.Topics.Implications

World "Implications"
Level 13
Title "演習3.6(2)：元の命題の対偶"

Introduction "
今度は元の命題「n が偶数なら n² は偶数」の対偶です。第12問では逆の対偶を示しましたが、本問では元の命題を示します。二つを混同しないようにしましょう。
"

/-- 演習3.6(2)：元の命題の対偶。表示された命題を証明してください。 -/
Statement (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp` で元の命題に戻します。"
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [even_iff_two_dvd, even_iff_two_dvd]` で偶数を2の倍数に書き換えます。"
  rw [even_iff_two_dvd, even_iff_two_dvd]
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で2 ∣ n を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨k, hk⟩` で n = 2*k を得ます。"
  rcases h with ⟨k, hk⟩
  Hint "存在を示すための具体的な証人を選ぶ。"
  Hint (hidden := true) "`use 2 * {k} ^ 2` で n² = 2*(2*k²) の証人を選びます。"
  use 2 * k ^ 2
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "環の演算規則で多項式の等式を確認する。"
  Hint (hidden := true) "`ring` で等式を証明します。"
  ring

Conclusion "
n = 2k なら n² = 2(2k²) です。元の命題を証明することでその対偶が得られました。
"

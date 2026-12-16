import Game.Topics.Implications

World "Implications"
Level 13
Title "元の命題の対偶"

Introduction "
今度は元の命題「n が偶数なら n² は偶数」の対偶です。第12問では逆の対偶を示しましたが、本問では元の命題を示します。二つを混同しないようにしましょう。
"

/-- 元の命題の対偶。 -/
Statement (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  Hint (strict := true) "目標は対偶の形です。n が偶数なら二乗も偶数になることに戻します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.contraIff (Even {n}) (Even ({n} ^ 2))).mp`"
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  Hint (strict := true) "前提と結論の偶数性を、ともに 2 で割り切れるという条件にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [even_iff_two_dvd, even_iff_two_dvd]`"
  rw [even_iff_two_dvd, even_iff_two_dvd]
  Hint (strict := true) "まず 2 が n を割り切ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "n を 2k と書くための整数 k を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "二乗すると 4k² です。2 で割ったときの商を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`use 2 * {k} ^ 2`"
  use 2 * k ^ 2
  Hint (strict := true) "n のところに、仮定から得た 2k を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "二乗を展開して、選んだ商の二倍になることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
もし n が偶数なら、n = 2k と書けるので n² = 4k² も偶数です。これは平方が偶数でないという仮定に反するため、n も偶数ではありません。
"

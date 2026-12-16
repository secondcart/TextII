import Game.Topics.Implications

World "Implications"
Level 11
Title "対偶の定理を具体的な整数に使う"

Introduction "
既に証明した TextII.contraIff と TextII.evenOfFour を組み合わせます。偶数でなければ4の倍数でない、という命題は4の倍数ならば偶数であるという命題の対偶です。
"

/-- 対偶の定理を具体的な整数に使う。 -/
Statement (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  Hint (strict := true) "偶数でないことから 4 の倍数でないことを示すには、逆向きに両方を否定した元の含意を使えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.contraIff (4 ∣ {n}) (Even {n})).mp`"
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  Hint (strict := true) "4 の倍数なら偶数であることを、すでに任意の整数について証明しました。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenOfFour {n}`"
  exact TextII.evenOfFour n

NewTheorem TextII.contraIff TextII.evenOfFour

Conclusion "
### 紙の証明
n が 4 の倍数なら n = 4k = 2(2k) と書けるので偶数である。この含意の対偶を取ると、n が偶数でなければ 4 の倍数ではないという所望の命題を得る。
"

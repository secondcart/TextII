import Game.Topics.Implications

World "Implications"
Level 17
Title "偽の仮定から何が言えるか"

Introduction "
P を「2は奇数」、Q を「3は偶数」とします。P → Q、Q、¬ P ∨ Q の真偽を先に考えましょう。P → Q が真だから Q が真、という推論には何が欠けているでしょうか。Leanでは含意と結論の否定を同時に証明します。
"

/-- 偽の仮定から何が言えるか。 -/
Statement : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  Hint (strict := true) "含意全体が真であることと、その結論だけを見ると偽であることを分けて確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意を、前提の否定と結論の選言に言い換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.impAsOr]`"
  rw [TextII.impAsOr]
  Hint (strict := true) "2 は奇数でないので、前提の否定を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "2 が奇数かどうかを、2 で割った余りが 1 かどうかで判定します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Int.odd_iff]`"
  rw [Int.odd_iff]
  Hint (strict := true) "実際の余りは 0 です。1 と異なることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "後半は 3 の偶数性の否定です。余りが 0 になるかに直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Int.even_iff]`"
  rw [Int.even_iff]
  Hint (strict := true) "3 を 2 で割った余りは 1 なので、結論の偶数性は偽です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem Int.odd_iff

Conclusion "
### 証明を振り返る
2 が奇数だという前提は偽なので、含意全体は真です。一方、3 が偶数だという結論は偽です。含意を使って結論を導くには、前提そのものの証明も必要です。
"

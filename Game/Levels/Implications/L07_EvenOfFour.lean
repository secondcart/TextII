import Game.Topics.Implications

World "Implications"
Level 7
Title "必要条件と十分条件：4の倍数ならば偶数"

Introduction "
すべての対象について `P → Q` が成り立つとき、`P` は `Q` の十分条件、`Q` は `P` の必要条件です。「4 の倍数ならば偶数」を証明して、二つの読み方を確かめましょう。
"

/-- 必要条件と十分条件：4の倍数ならば偶数。 -/
Statement : ∀ n : ℤ, 4 ∣ n → Even n := by
  Hint "4 の倍数である整数 n を任意に取りましょう。"
  Hint (hidden := true) "入力例　`intro n h`"
  intro n h
  Hint "4 が n を割り切るなら、n を 4 とある整数の積に書けます。その整数を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "目標の偶数性を、2 が n を割り切るという形に直しましょう。"
  Hint (hidden := true) "入力例　`rw [even_iff_two_dvd]`"
  rw [even_iff_two_dvd]
  Hint "n = 4k です。2 と何を掛ければ同じ積になりますか？"
  Hint (hidden := true) "入力例　`use 2 * {k}`"
  use 2 * k
  Hint "n を、最初に得た 4 と商の積に置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "4k と 2(2k) は同じです。積の括弧と係数を整理します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTactic ring
NewTheorem even_iff_two_dvd

Conclusion "
### 証明を振り返る
整数 `n` が 4 の倍数なら、ある整数 `k` を使って `n = 4 * k = 2 * (2 * k)` と書けます。したがって `n` は偶数です。「4 の倍数であることは偶数であるための十分条件」と「偶数であることは 4 の倍数であるための必要条件」は、同じ向きの含意を読んでいます。第11問ではこの証明を `TextII.evenOfFour` として使います。
"

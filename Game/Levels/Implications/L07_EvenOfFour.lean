import Game.Topics.Implications

World "Implications"
Level 7
Title "必要条件と十分条件：4の倍数ならば偶数"

Introduction "
P → Q がすべての対象について成り立つとき、P は Q の十分条件、Q は P の必要条件です。4の倍数であることは偶数であるための十分条件です。n = 4k と書き、n = 2(2k) を示しましょう。
"

/-- 必要条件と十分条件：4の倍数ならば偶数。 -/
Statement : ∀ n : ℤ, 4 ∣ n → Even n := by
  Hint (strict := true) "4 の倍数である整数 n を任意に取りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro n h`"
  intro n h
  Hint (strict := true) "4 が n を割り切るなら、n を 4 とある整数の積に書けます。その整数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "目標の偶数性を、2 が n を割り切るという形に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [even_iff_two_dvd]`"
  rw [even_iff_two_dvd]
  Hint (strict := true) "n = 4k です。2 と何を掛ければ同じ積になりますか？"
  Hint (hidden := true) (strict := true) "入力例　`use 2 * {k}`"
  use 2 * k
  Hint (strict := true) "n を、最初に得た 4 と商の積に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "4k と 2(2k) は同じです。積の括弧と係数を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTactic ring
NewTheorem even_iff_two_dvd

Conclusion "
### 証明を振り返る
偶数であることは4の倍数であるための必要条件です。`even_iff_two_dvd` は偶数の定義 n = k + k と2の倍数という表現を結び付けます。この証明を TextII.evenOfFour として利用します。
"

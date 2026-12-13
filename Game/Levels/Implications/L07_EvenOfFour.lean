import Game.Topics.Implications

World "Implications"
Level 7
Title "必要条件と十分条件：4の倍数ならば偶数"

Introduction "
P → Q がすべての対象について成り立つとき、P は Q の十分条件、Q は P の必要条件です。4の倍数であることは偶数であるための十分条件です。n = 4k と書き、n = 2(2k) を示しましょう。
"

/-- 必要条件と十分条件：4の倍数ならば偶数。表示された命題を証明してください。 -/
Statement : ∀ n : ℤ, 4 ∣ n → Even n := by
  Hint "`intro n h` で任意の整数と4の倍数という仮定を導入します。"
  intro n h
  Hint "`rcases {h} with ⟨k, hk⟩` で n = 4*k の証人を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "`rw [even_iff_two_dvd]` でゴールを 2 ∣ n にします。"
  rw [even_iff_two_dvd]
  Hint "n = 2*(2*k) なので `use 2 * {k}` を実行します。"
  use 2 * k
  Hint "`rw [{hk}]` で n を 4*k に置き換えます。"
  rw [hk]
  Hint "`ring` で残った多項式の等式を証明します。"
  ring

NewTactic ring
NewTheorem even_iff_two_dvd

Conclusion "
偶数であることは4の倍数であるための必要条件です。`even_iff_two_dvd` は偶数の定義 n = k + k と2の倍数という表現を結び付けます。この証明を TextII.evenOfFour として利用します。
"

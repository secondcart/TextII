import Game.Doc.Implications

namespace TextII

/-- 含意を選言で表す。 -/
theorem impAsOr (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  apply h
  exact hp
  left
  exact hp
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq

/-- 含意の否定を導く。 -/
theorem negImp (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  rw [TextII.impAsOr P Q]
  rw [TextII.deMorganOr (¬ P) Q]
  rw [Classical.not_not]

/-- 元の命題と対偶の同値。 -/
theorem contraIff (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  intro h hnq hp
  apply hnq
  apply h
  exact hp
  intro h hp
  by_contra hnq
  apply h hnq
  exact hp

/-- 整数が 4 の倍数なら偶数である。 -/
theorem evenOfFour : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring

/-- 整数の平方が偶数なら、元の整数も偶数である。 -/
theorem evenOfSquare (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring

end TextII

/-- `TextII.impAsOr P Q : (P → Q) ↔ (¬ P ∨ Q)`
古典論理では「`P` ならば `Q`」は「`P` が偽、または `Q` が真」と同値です。
`rw [TextII.impAsOr P Q]` で含意を選言に書き換えられます。 -/
TheoremDoc TextII.impAsOr as "含意と選言の同値（TextII.impAsOr）"

/-- `TextII.negImp P Q : ¬ (P → Q) ↔ (P ∧ ¬ Q)`
含意が偽になるのは、前提が真で結論が偽のときです。
`h : ¬ (P → Q)` から `(TextII.negImp P Q).mp h` で `P ∧ ¬ Q` を取り出せます。 -/
TheoremDoc TextII.negImp as "含意の否定（TextII.negImp）"

/-- `TextII.contraIff P Q : (P → Q) ↔ (¬ Q → ¬ P)`
`(TextII.contraIff P Q).mp` は元の含意から対偶を導きます。
`(TextII.contraIff P Q).mpr` は対偶から元の含意を導きます。 -/
TheoremDoc TextII.contraIff as "含意と対偶の同値（TextII.contraIff）"

/-- `TextII.evenOfFour n : 4 ∣ n → Even n`
整数 `n` が 4 の倍数なら、`n = 4 * k = 2 * (2 * k)` と書けるので偶数です。
`h : 4 ∣ n` があれば `TextII.evenOfFour n h` で `Even n` が得られます。 -/
TheoremDoc TextII.evenOfFour as "4の倍数は偶数（TextII.evenOfFour）"

/-- `TextII.evenOfSquare n : Even (n ^ 2) → Even n`
整数 `n` が奇数なら、その平方も奇数です。したがって平方が偶数なら、元の整数も偶数です。
`apply TextII.evenOfSquare n` でゴール `Even n` を `Even (n ^ 2)` に変えられます。 -/
TheoremDoc TextII.evenOfSquare as "平方が偶数なら元も偶数（TextII.evenOfSquare）"

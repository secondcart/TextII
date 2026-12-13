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

/-- 必要条件と十分条件：4の倍数ならば偶数。 -/
theorem evenOfFour : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring

/-- 演習3.6(1)：逆を対偶で証明する。 -/
theorem evenOfSquare (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring

end TextII

/-- 含意を選言で表すを証明した定理です。 -/
TheoremDoc TextII.impAsOr as "含意を選言で表す（TextII.impAsOr）"
/-- 含意の否定を導くを証明した定理です。 -/
TheoremDoc TextII.negImp as "含意の否定を導く（TextII.negImp）"
/-- 元の命題と対偶の同値を証明した定理です。 -/
TheoremDoc TextII.contraIff as "元の命題と対偶の同値（TextII.contraIff）"
/-- 必要条件と十分条件：4の倍数ならば偶数を証明した定理です。 -/
TheoremDoc TextII.evenOfFour as "必要条件と十分条件：4の倍数ならば偶数（TextII.evenOfFour）"
/-- 演習3.6(1)：逆を対偶で証明するを証明した定理です。 -/
TheoremDoc TextII.evenOfSquare as "演習3.6(1)：逆を対偶で証明する（TextII.evenOfSquare）"

import Game.Topics.Implications

/-! 第3回「含意と同値」の紙の課題と別解。 -/

namespace TextII.World03Supplement

-- 第2問の紙の課題。前提が偽なら、含意と結論の否定が両立します。
example : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  constructor
  · rw [TextII.impAsOr]
    left
    rw [Int.odd_iff]
    norm_num
  · rw [Int.even_iff]
    norm_num

-- 第3問。逆方向では、与えられた選言を分けるだけで十分です。
theorem orToImp (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  · exact False.elim (hnp hp)
  · exact hq

#print axioms TextII.impAsOr
#print axioms orToImp

-- 第6問。模範解答とは違う偶数を選びます。
example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  intro h
  have he : Even (6 : ℤ) := ⟨3, rfl⟩
  have h4 : (4 : ℤ) ∣ 6 := h 6 he
  norm_num at h4

-- 第9問。紙の証明の順に、途中で得られた Q に名前を付けます。
example (P Q R : Prop) (h : P ↔ Q) (k : R ↔ Q) (hp : P) : R := by
  have hq : Q := h.mp hp
  exact k.mpr hq

-- 第15問。6 の平方は 4 の倍数ですが、6 は 4 の倍数ではありません。
example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  intro h
  have hs : (4 : ℤ) ∣ (6 : ℤ) ^ 2 := ⟨9, by norm_num⟩
  have h4 : (4 : ℤ) ∣ 6 := h 6 hs
  norm_num at h4

-- 第17問。逆に対する「含意と対偶の同値」が、逆と裏の同値になります。
example (P Q : Prop) : (Q → P) ↔ (¬ P → ¬ Q) := by
  exact TextII.contraIff Q P

example : ¬ (∀ n : ℤ, ¬ (4 ∣ n) → ¬ Even n) := by
  intro h
  have hn4 : ¬ (4 ∣ (6 : ℤ)) := by norm_num
  apply h 6 hn4
  exact ⟨3, rfl⟩

-- 第17問の紙の課題。3 では裏が真で、元の含意の否定は偽です。
example : ¬ (4 ∣ (3 : ℤ)) → ¬ Even (3 : ℤ) := by
  intro _
  rw [Int.even_iff]
  norm_num

example : ¬ (¬ (4 ∣ (3 : ℤ) → Even (3 : ℤ))) := by
  intro h
  have h4 := ((TextII.negImp _ _).mp h).1
  norm_num at h4

end TextII.World03Supplement

import Game.Topics.Connectives

/-! 第2回の別解と、連言の否定に使う原理を確かめます。 -/

namespace TextII.World02Supplement

-- 第1問。否定をそのまま含意として使えます。
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  intro h
  exact h.2 h.1

-- 第2問。二つの仮定から連言を一度に作ります。
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  unfold TextII.inside
  exact And.intro h₀ h₁

-- 第6問。排中律を明示的に呼び出します。
example (P : Prop) : P ∨ ¬ P := by
  exact Classical.em P

-- 第7問の順方向をすべての命題について仮定すると、弱排中律が得られます。
-- 逆に、弱排中律だけからこの向きを示せます。
theorem deMorganAnd_iff_weakExcludedMiddle :
    (∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q) ↔ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro dm P
    apply dm P (¬ P)
    intro h
    exact h.2 h.1
  · intro weak P Q h
    rcases weak P with hn | hnn
    · left
      exact hn
    · right
      intro hq
      apply hnn
      intro hp
      exact h ⟨hp, hq⟩

-- 利用した公理を比較します。どの証明でどの公理を使ったかが表示されます。
#print axioms TextII.deMorganAnd
#print axioms TextII.deMorganOr
#print axioms deMorganAnd_iff_weakExcludedMiddle

-- 第11問。奇数である 3 を使うと、今度は結論の右側と矛盾します。
example : ¬ (∀ n : ℤ, ¬ (Even n ∧ 3 ∣ n) → (¬ Even n ∧ ¬ (3 ∣ n))) := by
  intro h
  have hne : ¬ Even (3 : ℤ) := by
    intro he
    rcases he with ⟨k, hk⟩
    omega
  have hNotBoth : ¬ (Even (3 : ℤ) ∧ 3 ∣ (3 : ℤ)) := by simp [hne]
  have hbad := h 3 hNotBoth
  exact hbad.2 (by norm_num)

-- 第12問。第2問と同じ構成子を使います。
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  exact And.intro he h3

end TextII.World02Supplement

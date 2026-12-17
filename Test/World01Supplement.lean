import Game.Topics.Propositions

/-! 第1回の導入で使った例と、模範解答とは別の証明を Lean で確かめます。 -/

-- 第10問。束縛変数の名前が違っても同じ命題です。
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔ (∀ t : ℝ, 0 ≤ t ^ 2) := by
  exact Iff.rfl

-- 第13問。h x が連言の証明なので、そこから直接左側を取り出せます。
example (P Q : ℝ → Prop) : (∀ x, P x ∧ Q x) → ∀ x, P x := by
  intro h x
  exact (h x).1

-- 第14問。具体的な自然数の素数性を norm_num で調べます。
example : Nat.Prime 11 := by
  norm_num

example : Nat.Prime 101 := by
  norm_num

-- 第16問の導入。証人を指定すると、残りのゴールは 5 > 4 になります。
example : ∃ n : ℕ, n > 4 := by
  refine ⟨5, ?_⟩
  decide

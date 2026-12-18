import Game.Topics.Quantifiers

/-! 第4回「量化記号」の別解と、式の読み方を確かめる例。 -/

namespace TextII.World04Supplement

-- 第8問。x を受け取ってからなら、証人は x + 1 以外にも選べます。
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 2
  linarith

-- 第9問。すべての x に使えるという仮定を、候補自身より大きい数にも使えます。
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y + 1 := hy (y + 1)
  linarith

-- 第12問の逆方向。反例が一つあれば、排中律を使わずに全称命題を否定できます。
theorem counterexample {α : Type*} (A : Set α) (P : α → Prop)
    (h : ∃ x ∈ A, ¬ P x) : ¬ (∀ x ∈ A, P x) := by
  intro hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)

-- 第16問。外側の書き換えの後、対象の式には ∃ で束縛された x が現れます。
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) :
    (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  -- この位置では通常の rw が成功しないことも確認します。
  fail_if_success rw [TextII.notBExists]
  simp only [TextII.notBExists]

-- 第18問。第17問の結果を h として受け取っても証明できます。
example (h : ∀ x : ℝ, ∃ y : ℝ, x + y = 0) :
    ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro hex
  rcases hex with ⟨x, hx⟩
  rcases h x with ⟨y, hy⟩
  exact hx y hy

-- 第19・20問。全体集合への所属を外す向きは、どちらの量化記号でも使えます。
example {α : Type*} (P : α → Prop) : (¬ (∃ x, P x)) ↔ ∀ x, ¬ P x := by
  have h := TextII.notBExists Set.univ P
  rw [Set.exists_mem_univ, Set.forall_mem_univ] at h
  exact h

-- 第21・22・25問。インベントリの .mp の用例です。
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x, P x)) : ∃ x, ¬ P x := by
  exact (TextII.notAll P).mp h

example {α : Type*} (P : α → Prop) (h : ¬ (∃ x, P x)) (a : α) : ¬ P a := by
  exact (TextII.notExists P).mp h a

-- 第22・23問。正の自然数を自然数として見るとき、二つの書き方は同じ値を指します。
example (n : TextII.PosNat) : (↑n : ℕ) = n.val := by
  rfl

example (m n : TextII.PosNat) : ((↑m : ℕ) ≤ ↑n) ↔ m.val ≤ n.val := by
  exact Iff.rfl

-- 第25問。反例では n = N も、誤差がちょうど ε になる場合も許されます。
-- 定数列 1 と L = 0 に対し、ε = 1 を先に固定し、各 N について n = N と取れます。
example :
    let a : TextII.PosNat → ℝ := fun _ => 1
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - 0| ≥ ε := by
  dsimp only
  refine ⟨1, by norm_num, ?_⟩
  intro N
  exact ⟨N, le_rfl, by norm_num⟩

-- 使った公理を調べます。第12問の同値全体と、その逆方向だけの証明を区別します。
#print axioms TextII.notBForall
#print axioms counterexample
#print axioms TextII.notBExists
#print axioms TextII.notAll
#print axioms TextII.notExists

end TextII.World04Supplement

import Game.Topics.Propositions

/-! ゲームの模範解答を通常の Lean で検証する。 -/

-- 1. 真な命題：2 + 3 = 5
example : (2 : ℕ) + 3 = 5 := by
  norm_num

-- 2. 偽な命題：7は偶数ではない
example : ¬ Even (7 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- 3. PropとBoolを区別する
example : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  constructor
  decide
  decide

-- 4. 反例：「すべての素数は奇数である」を否定する
example : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  intro h
  have hp : Nat.Prime 2 := by exact Nat.prime_two
  have ho : Odd (2 : ℕ) := h 2 hp
  rcases ho with ⟨k, hk⟩
  omega

-- 5. 命題関数に値を代入する
example : SquareNonnegative (-3) := by
  unfold SquareNonnegative
  norm_num

-- 6. 同じ命題関数でも真偽は変わる
example : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  constructor
  unfold SquareGreaterThanOne
  norm_num
  unfold SquareGreaterThanOne
  norm_num

-- 7. 実数xを固定した命題
example (x : ℝ) : SquareNonnegative x := by
  unfold SquareNonnegative
  exact sq_nonneg x

-- 8. 全称量化で変数を束縛する
example : ∀ x : ℝ, SquareNonnegative x := by
  intro x
  unfold SquareNonnegative
  exact sq_nonneg x

-- 9. 自由変数yと束縛変数x
example (y : ℝ) : HasGreater y := by
  unfold HasGreater
  use y + 1
  linarith

-- 10. 束縛変数の名前を変えてもよい
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  constructor
  intro h
  intro t
  exact h t
  intro h
  intro x
  exact h x

-- 11. 変数捕獲：名前を変えると意味が変わる例
example : ¬ (∃ y : ℝ, y > y) := by
  intro h
  rcases h with ⟨y, hy⟩
  linarith

-- 12. 命題変数PとQ
example (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.1

-- 13. 命題関数PとQ
example (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  intro h
  exact h.1

-- 14. 演習：11は素数である
example : Nat.Prime 11 := by
  decide

-- 15. 演習：すべての実数で平方＋1は正
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  intro x
  nlinarith [sq_nonneg x]

-- 16. 演習：平方が9/4になる有理数が存在する
example : ∃ x : ℚ, x ^ 2 = 9 / 4 := by
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num

import Game.Topics.Propositions
import Game.Topics.Connectives
import Game.Topics.Implications
import Game.Topics.Quantifiers
import Game.Topics.Inference
import Game.Topics.Sets
import Game.Topics.SetOperations
import Game.Topics.SetFamilies
import Game.Topics.PowersetsProducts
import Game.Topics.Relations
import Game.Topics.EquivalenceRelations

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

example (P : Prop) : ¬ (P ∧ ¬ P) := by
  change (P ∧ ¬ P) → False
  intro h
  rcases h with ⟨hp, hnp⟩
  apply hnp
  exact hp

example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  unfold TextII.inside
  constructor
  exact h₀
  exact h₁

example (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  rcases h with ⟨hp, hq⟩
  left
  exact hp

example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq

example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  constructor
  refine ⟨3, ?_⟩
  norm_num
  constructor
  refine ⟨2, ?_⟩
  norm_num
  left
  refine ⟨3, ?_⟩
  norm_num

example (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  intro hq
  apply h
  constructor
  exact hp
  exact hq
  left
  exact hp
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq

example (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h
  rcases h with ⟨hnp, hnq⟩
  intro hpq
  rcases hpq with hp | hq
  apply hnp
  exact hp
  apply hnq
  exact hq

example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  by_cases hp : P
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]

example (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  rw [not_lt, not_lt]

example : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  constructor
  intro h
  rcases h with ⟨he, h3⟩
  rcases h3 with ⟨k, hk⟩
  omega
  intro h
  rcases h with ⟨hne, hn3⟩
  apply hne
  refine ⟨1, ?_⟩
  norm_num

example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  constructor
  exact he
  exact h3

example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  rcases h with ⟨he, h3⟩
  right
  exact h3

example (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  exact TextII.deMorganOr (Even n) (3 ∣ n)

example (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  exact TextII.deMorganAnd (Even n) (3 ∣ n)

example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  intro h
  rcases h with ⟨hp, hqr⟩
  rcases hqr with hq | hr
  left
  constructor
  exact hp
  exact hq
  right
  constructor
  exact hp
  exact hr
  intro h
  rcases h with hpq | hpr
  rcases hpq with ⟨hp, hq⟩
  constructor
  exact hp
  left
  exact hq
  rcases hpr with ⟨hp, hr⟩
  constructor
  exact hp
  right
  exact hr

example : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  intro h
  exfalso
  norm_num at h

example : ¬ Even (3 : ℤ) := by
  rw [Int.even_iff]
  norm_num

example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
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

example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  rw [TextII.impAsOr P Q]
  rw [TextII.deMorganOr (¬ P) Q]
  rw [Classical.not_not]

example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  intro h hnq hp
  apply hnq
  apply h
  exact hp
  intro h hp
  by_contra hnq
  apply h hnq
  exact hp

example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  intro h
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  norm_num at h4

example : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring

example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  apply h.mp
  exact hp

example (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  apply h.mpr
  exact hq

example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  constructor
  exact h.mp
  exact h.mpr
  intro h
  rcases h with ⟨hpq, hqp⟩
  constructor
  exact hpq
  exact hqp

example (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  exact TextII.evenOfFour n

example (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring

example (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  rw [even_iff_two_dvd, even_iff_two_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2
  rw [hk]
  ring

example (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  use 4 * k ^ 2
  rw [hk]
  ring

example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  intro h
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  norm_num at h4

example (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  constructor
  intro h
  rw [even_iff_two_dvd] at h
  rcases h with ⟨k, hk⟩
  use k ^ 2
  rw [hk]
  ring
  intro h
  apply TextII.evenOfSquare n
  apply TextII.evenOfFour (n ^ 2)
  exact h

example : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  constructor
  rw [TextII.impAsOr]
  left
  rw [Int.odd_iff]
  norm_num
  rw [Int.even_iff]
  norm_num

example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x

example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  apply h
  exact ha

example : ∃ x : ℝ, x ^ 2 = 9 := by
  refine ⟨3, ?_⟩
  norm_num

example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  rcases h with ⟨x, hxA, hp, hq⟩
  refine ⟨x, ?_⟩
  exact ⟨hxA, hp⟩

example : ∃! x : ℝ, 2 * x = 6 := by
  refine ⟨3, ?_, ?_⟩
  norm_num
  intro y hy
  linarith

example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  intro x hx
  change 0 < x at hx
  exact le_of_lt hx

example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  refine ⟨2, ?_, ?_⟩
  change 0 < (2 : ℝ)
  norm_num
  norm_num

example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 1
  linarith

example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y + 1 := hy (y + 1)
  linarith

example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  constructor
  intro h y x
  exact h x y
  intro h x y
  exact h y x

example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  constructor
  intro h
  rcases h with ⟨x, y, hp⟩
  exact ⟨y, x, hp⟩
  intro h
  rcases h with ⟨y, x, hp⟩
  exact ⟨x, y, hp⟩

example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x hx
  by_contra hpx
  exact hnone ⟨x, hx, hpx⟩
  intro h hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)

example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp

example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  intro x hx
  exfalso
  change False at hx
  exact hx

example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  intro h
  rcases h with ⟨x, hx, hp⟩
  change False at hx
  exact hx

example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  simp only [TextII.notBExists]

example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  intro x
  refine ⟨-x, ?_⟩
  ring

example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro h
  rcases h with ⟨x, hx⟩
  apply hx (-x)
  ring

example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x
  by_contra hx
  exact hnone ⟨x, hx⟩
  intro h hall
  rcases h with ⟨x, hx⟩
  exact hx (hall x)

example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h hex
  rcases hex with ⟨x, hx⟩
  exact h x hx

example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  rw [TextII.notAll]
  simp only [not_le]

example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  rw [TextII.notExists]
  simp only [TextII.notAll, not_le]

example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  intro n
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  change n.val + 1 > n.val
  omega

example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  push Not at h
  exact h

example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  constructor
  intro h
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  refine ⟨ε, hpos, ?_⟩
  intro N
  have hn := (TextII.notExists _).mp hN N
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  exact ⟨n, hge, (not_lt).mp hbad⟩
  intro h hconv
  rcases h with ⟨ε, hpos, hfail⟩
  rcases hconv ε hpos with ⟨N, hN⟩
  rcases hfail N with ⟨n, hge, hbad⟩
  exact (not_lt.mpr hbad) (hN n hge)

-- 第5ワールド：恒真式と推論

example (P : Prop) : P ∨ ¬ P := by
  classical
  by_cases hp : P
  left
  exact hp
  right
  exact hp

example : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  constructor
  decide
  constructor
  decide
  constructor
  decide
  decide

example : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  apply h True False
  exact True.intro

example (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq

example (P : Prop) : (¬ ¬ P) ↔ P := by
  classical
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp

example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  exact hnp hp
  exact hnq hq

example (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h hpq
  rcases hpq with hp | hq
  exact h.1 hp
  exact h.2 hq

example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  exact ⟨h.mp, h.mpr⟩
  intro h
  exact ⟨h.1, h.2⟩

example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq
  exact hp

example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq at hp
  exact hp

example (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  have hq : Q := hpq hp
  constructor
  exact hp
  exact hq

example (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  intro h
  rcases h with ⟨hp, hpq⟩
  exact hpq hp

example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  intro hp
  apply hnq
  apply hpq
  exact hp

example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  exact h False True hpq True.intro

example : ∃ x : ℤ, x + 1 = 3 := by
  refine ⟨2, ?_⟩
  norm_num

example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  classical
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩

example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

example (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  cases p
  cases q
  decide
  decide
  cases q
  decide
  decide

example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact TextII.impAsOr P Q

example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp

example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  intro h
  have hpq : False → True := fun _ => True.intro
  have hnp : ¬ False := fun hf => hf
  exact h False True hpq hnp True.intro

-- 第6ワールド：集合と要素

example : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  left
  rfl

example : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  intro h
  rcases h with h1 | h2 | h3
  norm_num at h1
  norm_num at h2
  norm_num at h3

example : (1 : ℝ) ∈ TextII.squareBelowFour := by
  change (1 : ℝ) ^ 2 < 4
  norm_num

example (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  change x ^ 2 < 4 at hx
  exact hx

example : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  rcases h with h1 | h2 | h3
  exact Or.inr (Or.inr h1)
  exact Or.inr (Or.inl h2)
  exact Or.inl h3
  intro h
  rcases h with h3 | h2 | h1
  exact Or.inr (Or.inr h3)
  exact Or.inr (Or.inl h2)
  exact Or.inl h1

example : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  ext x
  change (x = 1 ∨ x = 1 ∨ x = 2 ∨ x = 3) ↔ (x = 1 ∨ x = 2 ∨ x = 3)
  simp only [← or_assoc, or_self]

example {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  constructor
  intro h
  intro x hx
  exact h hx
  intro h
  intro x hx
  exact h x hx

example : ({1} : Set ℤ) ⊆ {1, 2} := by
  intro x hx
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  simp

example {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hxB : x ∈ B := hAB hx
  apply hBC
  exact hxB

example {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  intro h
  subst B
  constructor
  intro x hx
  exact hx
  intro x hx
  exact hx
  intro h
  rcases h with ⟨hAB, hBA⟩
  ext x
  constructor
  intro hx
  exact hAB hx
  intro hx
  exact hBA hx

example {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  exact Set.Subset.antisymm hAB hBA

example : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  ext x
  change x ^ 2 < 4 ↔ -2 < x ∧ x < 2
  constructor
  intro hx
  constructor
  by_contra hn
  have h : x ≤ -2 := le_of_not_gt hn
  nlinarith [sq_nonneg (x + 2)]
  by_contra hn
  have h : 2 ≤ x := le_of_not_gt hn
  nlinarith [sq_nonneg (x - 2)]
  intro h
  rcases h with ⟨hl, hr⟩
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

example {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx

example {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  apply (TextII.eqIffSubsetBoth E F).mpr
  constructor
  intro x hx
  exact False.elim (hE x hx)
  intro x hx
  exact False.elim (hF x hx)

example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  simp

example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  simp [TextII.mixedC]

example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  simp [TextII.mixedC]

example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  simp [TextII.mixedC]

example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedC]

example : TextII.Obj.num 1 ∈ TextII.mixedA := by
  simp [TextII.mixedA]

example : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  simp [TextII.mixedA]

example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedA]

example : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  exact TextII.emptySubset TextII.mixedA

example : TextII.Obj.empty ∉ TextII.mixedA := by
  simp [TextII.mixedA]

-- 第7ワールド：集合演算

example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  rfl

example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  rfl

example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  change x ∈ A ∨ x ∈ B
  left
  exact hx

example {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  change x ∈ A ∧ x ∈ B
  constructor
  exact ha
  exact hb

example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  change x ∈ A ∧ x ∈ B at hx
  rcases hx with ⟨ha, hb⟩
  exact ha

example {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hb⟩
  exact ha

example {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx

example {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  rfl

example {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hnb⟩
  exact ha

example {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  rfl

example {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  ext x
  change (True ∧ x ∉ A) ↔ x ∉ A
  constructor
  intro h
  exact h.2
  intro h
  exact ⟨True.intro, h⟩

example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  constructor
  refine ⟨hu, ?_⟩
  intro ha
  exact hn (Or.inl ha)
  refine ⟨hu, ?_⟩
  intro hb
  exact hn (Or.inr hb)
  intro h
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  refine ⟨hu, ?_⟩
  intro hab
  rcases hab with ha | hb
  exact hna ha
  exact hnb hb

example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  classical
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  by_cases ha : x ∈ A
  right
  refine ⟨hu, ?_⟩
  intro hb
  exact hn ⟨ha, hb⟩
  left
  exact ⟨hu, ha⟩
  intro h
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  refine ⟨hu, ?_⟩
  intro hab
  exact hna hab.1
  refine ⟨hu, ?_⟩
  intro hab
  exact hnb hab.2

example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  constructor
  ext x
  change (¬ (x ∈ A ∨ x ∈ B)) ↔ (x ∉ A ∧ x ∉ B)
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  ext x
  change (¬ (x ∈ A ∧ x ∈ B)) ↔ (x ∉ A ∨ x ∉ B)
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)

example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))
  constructor
  intro h
  rcases h with ⟨ha, hbc⟩
  rcases hbc with hb | hc
  left
  exact ⟨ha, hb⟩
  right
  exact ⟨ha, hc⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  exact ⟨ha, Or.inl hb⟩
  exact ⟨ha, Or.inr hc⟩

example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  constructor
  intro h
  rcases h with ha | ⟨hb, hc⟩
  exact ⟨Or.inl ha, Or.inl ha⟩
  exact ⟨Or.inr hb, Or.inr hc⟩
  intro h
  rcases h with ⟨hab, hac⟩
  rcases hab with ha | hb
  exact Or.inl ha
  rcases hac with ha | hc
  exact Or.inl ha
  exact Or.inr ⟨hb, hc⟩

example {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rfl

example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  classical
  constructor
  intro h
  ext x
  constructor
  intro ha
  by_contra hnb
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  rw [h] at hx
  change False at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  change False at hx
  exact hx
  intro h
  subst B
  ext x
  change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False
  constructor
  intro hx
  rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩
  exact hna ha
  exact hna ha
  intro hf
  exact False.elim hf

example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  change (x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C))
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  constructor
  intro h
  rcases h with ⟨ha, hnb, hnc⟩
  exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
  intro h
  rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
  exact ⟨ha, hnb, hnc⟩

example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  exact TextII.relativeDeMorganUnion A B C

-- 第8ワールド：集合族と添字

example : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  exact Set.mem_singleton_iff.mpr rfl

example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  exact Set.mem_iUnion

example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  exact Set.mem_iInter

example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  rw [Set.mem_iUnion]
  exact ⟨j, hj⟩

example {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨j, hj⟩
  exact ⟨j, hj⟩

example {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  rw [Set.mem_iInter]
  intro i
  exact h i

example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  rw [Set.mem_iInter] at hx
  exact hx j

example {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  intro x hx
  rw [Set.mem_iUnion]
  exact ⟨j, hx⟩

example {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  intro x hx
  rw [Set.mem_iInter] at hx
  exact hx j

example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf

example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  ext x
  rw [Set.mem_iInter]
  change (∀ i, x ∈ A i) ↔ True
  constructor
  intro h
  exact True.intro
  intro h
  intro i
  exact False.elim (IsEmpty.false i)

example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  ext x
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨hu, i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf

example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  ext x
  change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U
  constructor
  intro h
  exact h.1
  intro hu
  refine ⟨hu, ?_⟩
  intro i
  exact False.elim (IsEmpty.false i)

example (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  exact exists_nat_gt x

example (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith

example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property

example (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn

example (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul

example : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  change -TextII.radius n < x ∧ x < TextII.radius n at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  change -TextII.radius n < 0 ∧ 0 < TextII.radius n
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp

example : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, x ∈ TextII.positiveOpen n) ↔ False
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  have h1 := hall k
  change 0 < x ∧ x < TextII.radius k at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf

example {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)
  rw [Set.mem_iUnion, Set.mem_iInter]
  change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi

example {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋂ i, A i))) ↔ x ∈ (⋃ i, (A i)ᶜ)
  rw [Set.mem_iInter, Set.mem_iUnion]
  change (¬ (∀ i, x ∈ A i)) ↔ ∃ i, x ∉ A i
  exact TextII.notAll (fun i => x ∈ A i)

example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  intro i
  refine ⟨hu, ?_⟩
  intro hi
  exact hn ⟨hu, ⟨i, hi⟩⟩
  intro h
  rcases h with ⟨hu, hall⟩
  refine ⟨hu, ?_⟩
  intro hex
  rcases hex with ⟨_, i, hi⟩
  exact (hall i).2 hi

example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  exact ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)

example : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ n, x ∈ TextII.closedFamily n) ↔ True
  constructor
  intro h
  exact True.intro
  intro h
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  have hb := abs_lt.mp hn
  constructor
  exact le_of_lt hb.1
  exact le_of_lt hb.2

example : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, x ∈ TextII.rayFamily n) ↔ False
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  have hx := hall n
  change (n.val : ℝ) ≤ x at hx
  linarith
  intro hf
  exact False.elim hf

example : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  rw [← TextII.complIInter TextII.centeredOpen]
  rw [TextII.centeredOpenInter]

-- World 09 / 1. 冪集合の定義
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

-- World 09 / 2. 空集合は冪集合の元
example {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  change (∅ : Set α) ⊆ A
  exact Set.empty_subset A

-- World 09 / 3. 集合自身は冪集合の元
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  change A ⊆ A
  intro x hx
  exact hx

-- World 09 / 4. 一点集合が冪集合に属する条件
example {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  change ({a} : Set α) ⊆ A ↔ a ∈ A
  constructor
  intro h
  apply h
  exact Set.mem_singleton_iff.mpr rfl
  intro ha
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

-- World 09 / 5. 空集合の冪集合は一点集合
example {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  apply Set.ext
  intro B
  change B ⊆ (∅ : Set α) ↔ B = ∅
  constructor
  intro hB
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  intro hB
  subst B
  exact Set.empty_subset (∅ : Set α)

-- World 09 / 6. 冪集合の包含
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  intro S hS
  change S ⊆ A at hS
  change S ⊆ B
  intro x hx
  have hxA : x ∈ A := hS hx
  exact hAB hxA

-- World 09 / 7. 有限集合の要素数
example : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  decide

-- World 09 / 8. 二つの元を持つ集合の冪集合
example : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide

-- World 09 / 9. 二つの元から作る部分集合の個数
example : TextII.two.powerset.card = 4 := by
  decide

-- World 09 / 10. 命題9.3：冪集合の要素数
example {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A

-- World 09 / 11. 順序対の二つの成分
example : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  constructor
  rfl
  rfl

-- World 09 / 12. 順序対の等号と成分の等号
example {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg (fun p : α × β => p.1) h
  exact congrArg (fun p : α × β => p.2) h
  intro h
  rcases h with ⟨hac, hbd⟩
  subst c
  subst d
  rfl

-- World 09 / 13. 順序対は順番を区別する
example : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  intro h
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  norm_num at hbad

-- World 09 / 14. 補足：Kuratowski の構成と第一成分
example {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  change S = ({a} : Set α) ∨ S = ({a, b} : Set α) at hS
  rcases hS with h1 | h2
  subst S
  exact Set.mem_singleton_iff.mpr rfl
  subst S
  change a = a ∨ a = b
  left
  rfl

-- World 09 / 15. 直積の定義
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  rfl

-- World 09 / 16. 直積への所属を証明する
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  change a ∈ A ∧ b ∈ B
  constructor
  exact ha
  exact hb

-- World 09 / 17. 直積から第一成分の所属を取り出す
example {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  change p.1 ∈ A ∧ p.2 ∈ B at hp
  exact hp.1

-- World 09 / 18. 直積と存在量化
example {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  constructor
  intro hz
  rcases z with ⟨a, b⟩
  change a ∈ A ∧ b ∈ B at hz
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  intro h
  rcases h with ⟨a, ha, b, hb, heq⟩
  subst z
  exact ⟨ha, hb⟩

-- World 09 / 19. 直積は一般に交換できない
example : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  intro h
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩
  rw [h] at hp
  change (1 : ℕ) ∈ ({2} : Set ℕ) ∧ (2 : ℕ) ∈ ({1} : Set ℕ) at hp
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  norm_num at hbad

-- World 09 / 20. 有限集合の直積の要素数
example {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  exact Finset.card_product A B

-- World 09 / 21. 演習9.6：三つの元の冪集合を列挙する
example : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  decide

-- World 09 / 22. 演習9.6：三つの元の冪集合の要素数
example : TextII.letters.powerset.card = 8 := by
  decide

-- World 09 / 23. 発展：相異なる三元の冪集合の要素数
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  norm_num [TextII.powersetCard, hcard]

-- World 09 / 24. 演習9.7(1)：A × B の列挙
example : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  decide

-- World 09 / 25. 演習9.7(1)：B × A の列挙
example : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  decide

-- World 09 / 26. 演習9.7(1)：直積の要素数
example : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  decide

-- World 09 / 27. 演習9.7(2)：B の冪集合を列挙する
example : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  decide

-- World 09 / 28. 演習9.7(2)：B の冪集合の要素数
example : TextII.exerciseB.powerset.card = 4 := by
  decide

-- World 09 / 29. 演習9.7(3)：空集合との直積
example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  apply Set.ext
  intro p
  change (p.1 ∈ A ∧ False) ↔ False
  constructor
  intro h
  exact h.2
  intro hf
  exact False.elim hf

-- World 10 / 1. 順序対の集合：大小関係の成立
example : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  norm_num

-- World 10 / 2. 順序を逆にすると関係は成立しない
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  change ¬ ((2 : ℕ) < 1)
  norm_num

-- World 10 / 3. 有限集合上の関係は直積の部分集合
example : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  intro p hp
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet
  exact ⟨hp.1, hp.2.1⟩

-- World 10 / 4. 命題関数としての二項関係
example : TextII.lessRel 2 5 := by
  unfold TextII.lessRel
  norm_num

-- World 10 / 5. 命題関数から順序対の集合へ
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  rfl

-- World 10 / 6. 順序対の集合から命題関数へ
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  rfl

-- World 10 / 7. 等号の反射性
example {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  unfold TextII.RelRefl
  intro a
  rfl

-- World 10 / 8. 部分集合上の反射性
example {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  unfold TextII.RelReflOn
  intro a ha
  unfold TextII.RelRefl at h
  exact h a

-- World 10 / 9. 等号の対称性
example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  unfold TextII.RelSymm
  intro a b hab
  rw [hab]

-- World 10 / 10. 等号の反対称性
example {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact hab

-- World 10 / 11. 等号の推移性
example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rw [hab]
  exact hbc

-- World 10 / 12. 自然数の順序：反射性
example : TextII.RelRefl TextII.leRel := by
  unfold TextII.RelRefl
  intro a
  change a ≤ a
  exact le_refl a

-- World 10 / 13. 自然数の順序：対称性の反例
example : ¬ TextII.RelSymm TextII.leRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  change (2 : ℕ) ≤ 1 at h21
  norm_num at h21

-- World 10 / 14. 自然数の順序：反対称性
example : TextII.RelAntisymm TextII.leRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a ≤ b at hab
  change b ≤ a at hba
  exact le_antisymm hab hba

-- World 10 / 15. 自然数の順序：推移性
example : TextII.RelTrans TextII.leRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  change a ≤ b at hab
  change b ≤ c at hbc
  change a ≤ c
  exact le_trans hab hbc

-- World 10 / 16. 整数の整除関係：成立
example : TextII.dvdRel 2 6 := by
  unfold TextII.dvdRel
  refine ⟨3, ?_⟩
  norm_num

-- World 10 / 17. 整数の整除関係：不成立
example : ¬ TextII.dvdRel 6 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- World 10 / 18. 整数の整除関係：反射性
example : TextII.RelRefl TextII.dvdRel := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.dvdRel
  refine ⟨1, ?_⟩
  ring

-- World 10 / 19. 整数の整除関係：推移性
example : TextII.RelTrans TextII.dvdRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.dvdRel
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

-- World 10 / 20. 整数の整除関係：対称性の反例
example : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  rcases h21 with ⟨k, hk⟩
  omega

-- World 10 / 21. 整数の整除関係：反対称性の反例
example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  unfold TextII.RelAntisymm at h
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  norm_num at hbad

-- World 10 / 22. 差が偶数となる関係：成立
example : TextII.evenDiff 1 3 := by
  unfold TextII.evenDiff
  refine ⟨-1, ?_⟩
  norm_num

-- World 10 / 23. 演習10.2(1)：反射性
example : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring

-- World 10 / 24. 演習10.2(2)：対称性
example : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega

-- World 10 / 25. 演習10.2(3)：反対称性の反例
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad

-- World 10 / 26. 演習10.2(4)：推移性
example : TextII.RelTrans TextII.evenDiff := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.evenDiff
  refine ⟨k + l, ?_⟩
  omega

-- World 10 / 27. 補充演習：厳密な大小関係は反射的でない
example : ¬ TextII.RelRefl TextII.lessRel := by
  intro h
  unfold TextII.RelRefl at h
  have h0 : TextII.lessRel 0 0 := h 0
  change (0 : ℤ) < 0 at h0
  norm_num at h0

-- World 10 / 28. 補充演習：厳密な大小関係の反対称性
example : TextII.RelAntisymm TextII.lessRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a < b at hab
  change b < a at hba
  omega

-- World 10 / 29. 総仕上げ：三つの性質を組み合わせる
example : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  constructor
  exact TextII.evenDiffSymm
  exact TextII.evenDiffTrans

-- World 11 / 1. 前回の復習：三つの性質から同値関係へ
example : Equivalence TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc

-- World 11 / 2. 3を法とする合同：成立
example : TextII.modRel 3 1 4 := by
  unfold TextII.modRel
  refine ⟨-1, ?_⟩
  norm_num

-- World 11 / 3. 3を法とする合同：不成立
example : ¬ TextII.modRel 3 1 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- World 11 / 4. 任意の法についての反射性
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring

-- World 11 / 5. 任意の法についての対称性
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]

-- World 11 / 6. 任意の法についての推移性
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]

-- World 11 / 7. 合同関係は同値関係
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

-- World 11 / 8. 同値類への所属の定義
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  rfl

-- World 11 / 9. 代表元自身は同値類に属する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  change R a a
  exact h.refl a

-- World 11 / 10. 命題11.4(1)：共通の元を持つ同値類は一致
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  change R x a at hxa
  change R x b at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  apply Set.ext
  intro y
  change R y a ↔ R y b
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)

-- World 11 / 11. 命題11.4(2)：同値性と同値類の等号
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  constructor
  intro hab
  apply TextII.classEqOfCommon h a b
  refine ⟨a, ?_, ?_⟩
  exact h.refl a
  exact hab
  intro heq
  have ha : a ∈ TextII.eqClass R a := h.refl a
  rw [heq] at ha
  exact ha

-- World 11 / 12. 合同な整数の同値類は等しい
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  refine ⟨1, ?_⟩
  norm_num

-- World 11 / 13. 分割の準備：各同値類は空でない
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩

-- World 11 / 14. 分割の準備：交わるブロックは一致する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩

-- World 11 / 15. 分割の準備：同値類で全体を覆う
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x

-- World 11 / 16. 定理11.6前半：同値関係から分割を作る
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  unfold TextII.IsPartition
  constructor
  intro S hS
  exact TextII.classNonempty h S hS
  constructor
  intro S hS T hT x hxS hxT
  exact TextII.classOverlap h S T hS hT x hxS hxT
  intro x
  exact TextII.classCover h x

-- World 11 / 17. 分割から作る関係：反射性
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩

-- World 11 / 18. 分割から作る関係：対称性
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩

-- World 11 / 19. 分割から作る関係：推移性
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩

-- World 11 / 20. 定理11.6後半：分割から同値関係を作る
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc

-- World 11 / 21. 定理11.6：同値関係を一往復して復元する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  change R a c at ha
  change R b c at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩

-- World 11 / 22. 分割の復元の準備：ブロックと同値類の一致
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  apply Set.ext
  intro x
  change TextII.sameBlock P x a ↔ x ∈ S
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩

-- World 11 / 23. 定理11.6：分割を一往復して復元する
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  apply Set.ext
  intro S
  constructor
  intro hS
  rcases hS with ⟨a, heq⟩
  subst S
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  rw [TextII.blockClassEq hP T hT a ha]
  exact hT
  intro hS
  rcases hP.1 S hS with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [TextII.blockClassEq hP S hS a ha]

-- World 11 / 24. 商型：同値な代表元は等しい
example : TextII.q3 1 = TextII.q3 4 := by
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4
  apply Quotient.sound
  change TextII.modRel 3 1 4
  refine ⟨-1, ?_⟩
  norm_num

-- World 11 / 25. 商型：同値でない代表元は異なる
example : TextII.q3 1 ≠ TextII.q3 2 := by
  intro h
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  rcases hr with ⟨k, hk⟩
  omega

-- World 11 / 26. 演習11.8-A：法4の同値類の具体的な形
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  apply Set.ext
  intro x
  change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

-- World 11 / 27. 演習11.8-B準備：整数は剰余と合同
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega

-- World 11 / 28. 演習11.8-B準備：剰余は四通り
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

-- World 11 / 29. 演習11.8-B：同値類は四つの候補に限られる
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)
  have hr := TextII.mod4RemainderCases n
  rcases hr with h0 | h1 | h2 | h3
  left
  rw [h0] at heq
  exact heq
  right
  left
  rw [h1] at heq
  exact heq
  right
  right
  left
  rw [h2] at heq
  exact heq
  right
  right
  right
  rw [h3] at heq
  exact heq

-- World 11 / 30. 演習11.8-C：四つの同値類は互いに異なる
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega

-- World 11 / 31. 演習11.8総仕上げ：商集合を列挙する
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  apply Set.ext
  intro S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro hS
  rcases hS with ⟨n, heq⟩
  subst S
  exact TextII.mod4Four n
  intro hS
  rcases hS with h0 | h1 | h2 | h3
  subst S
  exact ⟨0, rfl⟩
  subst S
  exact ⟨1, rfl⟩
  subst S
  exact ⟨2, rfl⟩
  subst S
  exact ⟨3, rfl⟩

-- World 11 / 32. 演習11.9準備：二つのブロックへの所属条件
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with hS | hS
  subst S
  left
  exact ⟨ha, hb⟩
  subst S
  right
  exact ⟨ha, hb⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock
  right
  rfl

-- World 11 / 33. 演習11.9：分割が定める関係を列挙する
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro p
  rcases p with ⟨a, b⟩
  change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]
  omega

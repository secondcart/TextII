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
import Game.Topics.OrderRelations
import Game.Topics.Maps
import Game.Topics.Bijections
import Game.Topics.ImagesPreimages
import Game.Topics.CompositionQuotients
import Game.Topics.FiniteInfinite
import Game.Topics.CardinalityBijections
import Game.Topics.CountableSets
import Game.Topics.UncountableSets
import Game.Topics.CantorTheorem
import Game.Topics.NaiveSetTheory
import Game.Topics.ZFCAxioms
import Game.Topics.ChoiceAxiom
import Game.Topics.NaturalConstruction
import Game.Topics.NumberConstruction
import Game.Topics.StructureIsomorphisms
import Game.Topics.BasicExercises
import Game.Topics.AdvancedExercises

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

example {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  unfold TextII.IsPartialRel
  constructor
  intro S x hx
  exact hx
  constructor
  intro S T hST hTS
  exact Set.Subset.antisymm hST hTS
  intro S T V hST hTV x hx
  have hxT : x ∈ T := hST hx
  exact hTV hxT

example : TextII.RelRefl TextII.dvdOrder := by
  intro a
  change a.val ∣ a.val
  refine ⟨1, ?_⟩
  ring

example : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  change a.val ∣ b.val at hab
  change b.val ∣ a.val at hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2

example : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
  change a.val ∣ b.val at hab
  change b.val ∣ c.val at hbc
  change a.val ∣ c.val
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

example : TextII.IsPartialRel TextII.dvdOrder := by
  constructor
  exact TextII.dvdOrderRefl
  constructor
  exact TextII.dvdOrderAnti
  exact TextII.dvdOrderTrans

example : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  intro a b
  exact le_total a b

example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  have hmn : R m n := hn.2 m hm.1
  have hnm : R n m := hm.2 n hn.1
  exact hR.2.1 m n hmn hnm

example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  have hmn : R m n := hm.2 n hn.1
  have hnm : R n m := hn.2 m hm.1
  exact hR.2.1 m n hmn hnm

example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hmb, hne⟩
  have hbm : R b m := hm.2 b hb
  exact hne (hR.2.1 m b hmb hbm)

example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hbm, hne⟩
  have hmb : R m b := hm.2 b hb
  exact hne (hR.2.1 b m hbm hmb)

example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  classical
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  subst b
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩

example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  change (X \ {a}) ⊆ X ∧ (X \ {a}) ≠ X
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  classical
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  change x ∈ X ∧ x ∉ ({a} : Set α)
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  subst y
  exact hx
  apply hsub
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {2}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  classical
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  subst x
  apply hbT
  exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  apply haT
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩

example {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  intro h
  rcases h with ⟨m, hm⟩
  apply TextII.noUpperOmissions X a b hne
  refine ⟨m, hm.1, ?_, ?_⟩
  exact hm.2 _ (TextII.omitProper X a ha)
  exact hm.2 _ (TextII.omitProper X b hb)

example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  have hst : R s t := hs.2 t ht.1
  have hts : R t s := ht.2 s hs.1
  exact hR.2.1 s t hst hts

example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  have hst : R s t := ht.2 s hs.1
  have hts : R t s := hs.2 t ht.1
  exact hR.2.1 s t hst hts

example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  constructor
  exact hm.2
  intro u hu
  exact hu m hm.1

example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  exact ⟨hmem, hs.1⟩

example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  constructor
  exact hm.2
  intro l hl
  exact hl m hm.1

example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  exact ⟨hmem, hs.1⟩

example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  constructor
  intro h
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  constructor
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  intro h S hS x hx
  change S = ({1} : Set ℕ) ∨ S = {2} at hS
  rcases hS with heq | heq
  subst S
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.1
  subst S
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.2

example : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  constructor
  apply (TextII.singletonUpperIff _).mpr
  constructor
  simp
  simp
  intro U hU x hx
  have h := (TextII.singletonUpperIff U).mp hU
  change x = 1 ∨ x = 2 at hx
  rcases hx with heq | heq
  subst x
  exact h.1
  subst x
  exact h.2

example (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  constructor
  intro h
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  apply Set.Subset.antisymm
  intro x hx
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  exfalso
  omega
  exact Set.empty_subset L
  intro h
  subst L
  intro S hS
  exact Set.empty_subset S

example : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  constructor
  exact (TextII.singletonLowerIff ∅).mpr rfl
  intro L hL
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  subst L
  exact Set.empty_subset ∅

example (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  have h1 : u ≤ max u 0 := le_max_left u 0
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  constructor
  linarith
  linarith
  linarith

example : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  constructor
  intro x hx
  exact le_of_lt hx.2
  intro u hu
  by_contra h
  have hu1 : u < 1 := lt_of_not_ge h
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  have hle : x ≤ u := hu x hx
  linarith

example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  constructor
  linarith
  linarith

example : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  constructor
  intro x hx
  exact le_of_lt hx.1
  intro l hl
  by_contra h
  have hp : 0 < l := lt_of_not_ge h
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  have hle : l ≤ 1 - x := hl _ hy
  linarith

example {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  constructor
  intro x hx
  exact hx
  intro S hS
  exact hS

example {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  constructor
  exact Set.empty_subset X
  intro S hS
  exact Set.empty_subset S

example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

example : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  intro h
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  rcases h _ hs _ ht with hst | hts
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  omega
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  omega

example (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  have h : Nat.lcm 4 6 = 12 := rfl
  rw [← h]
  exact Nat.lcm_dvd_iff

example (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  constructor
  intro h
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  apply (TextII.dvd12Iff u.val).mpr
  exact ⟨h4, h6⟩
  intro h b hb
  have hd := (TextII.dvd12Iff u.val).mp h
  change b = TextII.p4 ∨ b = TextII.p6 at hb
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2

example : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  change (12 : ℕ) ∣ 12
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu

example : TextII.p12 ∉ TextII.B46 := by
  intro h
  change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn

example : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  intro h
  rcases h with ⟨m, hm⟩
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  subst m
  exact TextII.p12NotMem hm.1

/-! 第13ワールド：写像 -/

example : TextII.squareMap 3 = 9 := by
  unfold TextII.squareMap
  norm_num

example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  unfold TextII.squareMap
  ring

example {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  rfl

example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  refine ⟨f a, ?_, ?_⟩
  change f a = f a
  rfl
  intro b hb
  change f a = b at hb
  exact hb.symm

example : Fintype.card (Fin 3) = 3 := by
  simp only [Fintype.card_fin]

example (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]

example : Fintype.card (Fin 2 → Fin 2) = 4 := by
  exact TextII.finiteMapCard 2 2

example (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  unfold TextII.alternating
  simp [h]

example : TextII.triple 1 = 11 := by
  unfold TextII.triple
  decide

example {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

example {β : Type*} : ∃! f : Fin 0 → β, True := by
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  intro g hg
  funext i
  exact Fin.elim0 i

example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  rfl

example : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  rw [hx] at hnonneg
  exact hnonneg
  intro hy
  refine ⟨Real.sqrt y, ?_⟩
  exact Real.sq_sqrt hy

example (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  rfl

example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  funext x
  exact (Real.sqrt_sq_eq_abs x).symm

example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrArg (fun k : α → β => k x) h

example {α : Type*} (x : α) : id x = x := by
  rfl

example {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  rfl

example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  rfl

example {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  apply Set.ext
  intro y
  change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩

example {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  rfl

example (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  rfl

example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  rfl

example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  intro h
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval
  norm_num at hval

example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  change h (g (f x)) = h (g (f x))
  rfl

example {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl

example {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl

example : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨Real.sqrt (y + 1), ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring

example : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  change (Real.sqrt (y + 1)) ^ 2 - 1 = y
  rw [Real.sq_sqrt hnonneg]
  ring

example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨1, -1, ?_, ?_⟩
  norm_num
  unfold TextII.shiftedSquare
  norm_num

example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  have hroot := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  apply Subtype.ext
  exact hroot

example : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  funext x
  rfl

example : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  funext x
  change 2 * (x + 1) = 2 * x + 2
  ring

example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  norm_num at hv

-- 第14回 1. 単射の定義を読む
example {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  intro a b hab
  exact h a b hab

-- 第14回 2. 一次写像は単射
example : Function.Injective TextII.affine := by
  intro a b hab
  change 2 * a + 1 = 2 * b + 1 at hab
  linarith

-- 第14回 3. 全射の定義を読む
example {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  intro y
  exact h y

-- 第14回 4. 一次写像は全射
example : Function.Surjective TextII.affine := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  change 2 * ((y - 1) / 2) + 1 = y
  ring

-- 第14回 5. 全射と像が終域に一致すること
example {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  constructor
  intro hf
  apply Set.ext
  intro y
  change (∃ x, f x = y) ↔ True
  constructor
  intro hy
  exact True.intro
  intro hy
  exact hf y
  intro h
  intro y
  have hy : y ∈ (Set.univ : Set β) := True.intro
  rw [← h] at hy
  exact hy

-- 第14回 6. 平方写像の二つの値
example : TextII.squareMap 1 = TextII.squareMap (-1) := by
  unfold TextII.squareMap
  norm_num

-- 第14回 7. 平方写像は単射でない
example : ¬ Function.Injective TextII.squareMap := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  norm_num at hbad

-- 第14回 8. 平方写像は全射でない
example : ¬ Function.Surjective TextII.squareMap := by
  intro hf
  rcases hf (-1) with ⟨x, hx⟩
  change x ^ 2 = -1 at hx
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

-- 第14回 9. 一次写像は全単射
example : Function.Bijective TextII.affine := by
  constructor
  exact TextII.affineInjective
  exact TextII.affineSurjective

-- 第14回 10. 全単射と入力の一意存在
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  constructor
  intro hf y
  rcases hf with ⟨hi, hs⟩
  rcases hs y with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro z hz
  have heq : f z = f x := hz.trans hx.symm
  exact hi heq
  intro h
  constructor
  intro a b hab
  rcases h (f a) with ⟨x, hx, huniq⟩
  have ha : a = x := huniq a rfl
  have hb : b = x := huniq b hab.symm
  exact ha.trans hb.symm
  intro y
  rcases h y with ⟨x, hx, huniq⟩
  exact ⟨x, hx⟩

-- 第14回 11. 一次写像の逆：左から合成
example : TextII.affineInv ∘ TextII.affine = id := by
  funext x
  change (2 * x + 1 - 1) / 2 = x
  ring

-- 第14回 12. 一次写像の逆：右から合成
example : TextII.affine ∘ TextII.affineInv = id := by
  funext y
  change 2 * ((y - 1) / 2) + 1 = y
  ring

-- 第14回 13. 存在証明から証人を選ぶ
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  exact Classical.choose_spec h

-- 第14回 14. 全射から構成した写像は右逆写像
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)

-- 第14回 15. 単射性を使って左逆写像を得る
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)

-- 第14回 16. 左逆写像があれば単射
example {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  have heq : g (f a) = g (f b) := congrArg g hab
  rw [hl a, hl b] at heq
  exact heq

-- 第14回 17. 右逆写像があれば全射
example {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  exact hr y

-- 第14回 18. 合成の等号から左逆写像の条件へ
example {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  intro x
  exact congrArg (fun k : α → α => k x) hl

-- 第14回 19. 合成の等号から右逆写像の条件へ
example {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrArg (fun k : β → β => k y) hr

-- 第14回 20. 定理14.3：全単射と逆写像の存在
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  intro hf
  rcases hf with ⟨hi, hs⟩
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  funext x
  exact TextII.inverseLeft f hi hs x
  funext y
  exact TextII.inverseRight f hs y
  intro h
  rcases h with ⟨g, hl, hr⟩
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  constructor
  exact TextII.injectiveOfLeft hleft
  exact TextII.surjectiveOfRight hright

-- 第14回 21. 定理14.3：逆写像の一意性
example {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  funext y
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  have heq : g (f (h y)) = h y := hl (h y)
  rw [hr y] at heq
  exact heq

-- 第14回 22. 片側逆写像の反例：左の合成
example : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  funext x
  cases x
  rfl

-- 第14回 23. 片側逆写像の反例：右の合成は異なる
example : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  intro h
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  cases hbad

-- 第14回 24. 演習14.4(1)-A：整数の二倍は単射
example : Function.Injective TextII.doubleInt := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega

-- 第14回 25. 演習14.4(1)-B：整数の二倍は全射でない
example : ¬ Function.Surjective TextII.doubleInt := by
  intro hf
  rcases hf 1 with ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega

-- 第14回 26. 非負実数を終域とする平方写像の値
example : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  apply Subtype.ext
  exact TextII.squareEqualValues

-- 第14回 27. 演習14.4(2)-A：終域を変えても非単射
example : ¬ Function.Injective TextII.squareToNonneg := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  norm_num at hbad

-- 第14回 28. 演習14.4(2)-B：終域を変えると全射
example : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property

-- 第14回 29. 補充：非負実数上の平方は単射
example : Function.Injective TextII.squareOnNonneg := by
  intro a b hab
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  have hr := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  apply Subtype.ext
  exact hr

-- 第14回 30. 補充：非負実数上の平方は全射
example : Function.Surjective TextII.squareOnNonneg := by
  intro y
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property

-- 第14回 31. 補充：非負実数上の平方は全単射
example : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective

-- 第14回 32. 総仕上げ：平方写像の逆写像の存在
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  exact TextII.squareOnNonnegBijective

open Set

-- 第15回 1. 像の所属条件
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  rfl

-- 第15回 2. 像への所属を証明する
example {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  change ∃ a ∈ S, f a = f x
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl

-- 第15回 3. 逆像の所属条件
example {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  rfl

-- 第15回 4. 逆像への所属を証明する
example {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  change f x ∈ T
  exact hx

-- 第15回 5. 逆写像による像と逆像
example {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  apply Set.ext
  intro x
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  constructor
  intro hx
  refine ⟨f x, hx, ?_⟩
  exact hl x
  intro h
  rcases h with ⟨y, hy, hgy⟩
  rw [← hgy, hr y]
  exact hy

-- 第15回 6. 準備：非負の二数の積
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb

-- 第15回 7. 準備：平方の上界から下側の境界
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]

-- 第15回 8. 準備：平方の上界から上側の境界
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  by_contra hn
  have hlt : r < x := lt_of_not_ge hn
  have h1 : 0 < x - r := by linarith
  have h2 : 0 < x + r := by linarith
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  nlinarith only [h, hp]

-- 第15回 9. 平方の上界と区間の同値
example (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  constructor
  intro h
  constructor
  exact TextII.sqLeLower x r hr h
  exact TextII.sqLeUpper x r hr h
  intro h
  rcases h with ⟨hl, hu⟩
  have h1 : 0 ≤ x + r := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]

-- 第15回 10. 平方の下界と二つの範囲の同値
example (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  constructor
  intro h
  by_cases hl : x ≤ -r
  exact Or.inl hl
  right
  by_contra hu
  have hl' : -r < x := lt_of_not_ge hl
  have hu' : x < r := lt_of_not_ge hu
  have h1 : 0 < x + r := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
  intro h
  rcases h with hl | hu
  have h1 : 0 ≤ -r - x := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
  have h1 : 0 ≤ x - r := by linarith
  have h2 : 0 ≤ x + r := by linarith
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  nlinarith only [hp]

-- 第15回 11. 準備：半径2の上界
example (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have h := TextII.sqLeBound x 2 (by norm_num)
  norm_num at h
  exact h

-- 第15回 12. 準備：半径1の下界
example (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  have h := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at h
  exact h

-- 第15回 13. 区間の像：負の平方根を選ぶ一般形
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)
  constructor
  intro h
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  have hur : x ≤ r := by linarith
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  nlinarith only [hn, heq]
  nlinarith only [hb, heq]
  intro h
  rcases h with ⟨hy0, hyr⟩
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [hsq]

-- 第15回 14. 例15.1：区間 [-2,1] の像
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- 第15回 15. 例15.1：区間 [1,4] の逆像
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  apply Set.ext
  intro x
  change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
  constructor
  intro h
  rcases h with ⟨h, hl, hu⟩
  rcases h with hn | hp
  exact Or.inl ⟨hl, hn⟩
  exact Or.inr ⟨hp, hu⟩
  intro h
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  refine ⟨Or.inl hu, hl, ?_⟩
  linarith
  refine ⟨Or.inr hl, ?_, hu⟩
  linarith

-- 第15回 16. 負の区間の逆像は空集合
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  apply Set.ext
  intro x
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  constructor
  intro h
  linarith [h.2, sq_nonneg x]
  intro h
  exact False.elim h

-- 第15回 17. 一点集合の逆像は二点になる
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  apply Set.ext
  intro x
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  have hb := (TextII.sqLeTwo x).mp h1
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  rcases hc with hn | hp
  left
  linarith only [hb.1, hn]
  right
  linarith only [hb.2, hp]
  intro h
  rcases h with hn | hp
  subst x
  norm_num
  subst x
  norm_num

-- 第15回 18. 命題15.2：和集合の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∨ f x ∈ D) ↔ (f x ∈ C ∨ f x ∈ D)
  rfl

-- 第15回 19. 命題15.2：共通部分の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∈ D) ↔ (f x ∈ C ∧ f x ∈ D)
  rfl

-- 第15回 20. 命題15.2：補集合の逆像
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  apply Set.ext
  intro x
  change (¬ f x ∈ C) ↔ (¬ f x ∈ C)
  rfl

-- 第15回 21. 補足：差集合の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)
  rfl

-- 第15回 22. 像と和集合
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  apply Set.ext
  intro y
  change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  rcases hx with hs | ht
  left
  exact ⟨x, hs, heq⟩
  right
  exact ⟨x, ht, heq⟩
  intro h
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  exact ⟨s, Or.inl hs, heq⟩
  exact ⟨t, Or.inr ht, heq⟩

-- 第15回 23. 像と共通部分：常に成立する包含
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  constructor
  exact ⟨x, hx.1, heq⟩
  exact ⟨x, hx.2, heq⟩

-- 第15回 24. 単射なら共通部分の像で等号
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have heq : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf heq
  subst t
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

-- 第15回 25. 反例の準備：-1 の像に 1 が属する
example : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  refine ⟨-1, ?_, ?_⟩
  rfl
  change (-1 : ℝ) ^ 2 = 1
  norm_num

-- 第15回 26. 反例の準備：1 の像に 1 が属する
example : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  refine ⟨1, ?_, ?_⟩
  rfl
  change (1 : ℝ) ^ 2 = 1
  norm_num

-- 第15回 27. 例15.3：共通部分の像の反例
example : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  intro h
  have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith

-- 第15回 28. 演習15.4-A：像の逆像への包含
example {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  change f x ∈ f '' S
  exact TextII.imageIntro f S x hx

-- 第15回 29. 演習15.4-B：等号が成立しない例
example : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  intro h
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  rw [h] at hx
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  norm_num at hbad

-- 第15回 30. 単射なら像の逆像は元の集合
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  apply Set.Subset.antisymm
  intro x hx
  change f x ∈ f '' S at hx
  rcases hx with ⟨s, hs, heq⟩
  have he : s = x := hf heq
  rw [← he]
  exact hs
  exact TextII.subsetPreimageImage f S

-- 第15回 31. すべての像の逆像の等号から単射性
example {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  intro a b hab
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  rw [h {a}] at hb
  exact (Set.mem_singleton_iff.mp hb).symm

-- 第15回 32. 演習15.5-A：逆像の像からの包含
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  change f x ∈ T at hx
  rw [heq] at hx
  exact hx

-- 第15回 33. 演習15.5-B：区間 [-1,1] の逆像
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  apply Set.ext
  intro x
  change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)
  have hb := TextII.sqLeBound x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at hb
  constructor
  intro h
  exact hb.mp h.2
  intro h
  constructor
  linarith [sq_nonneg x]
  exact hb.mpr h

-- 第15回 34. 演習15.5-C：区間 [-1,1] の像
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- 第15回 35. 演習15.5-D：逆像の像の反例
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  intro h
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← h] at hx
  change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx
  linarith only [hx.1]

-- 第15回 36. 全射なら逆像の像は元の集合
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.imagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, heq⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy

-- 第15回 37. 補足：逆像の像は値域との共通部分
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  apply Set.ext
  intro y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  constructor
  change f x ∈ T at hx
  rw [← heq]
  exact hx
  exact ⟨x, heq⟩
  intro h
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy

-- 第15回 38. 総仕上げ：全単射なら二つの操作で元に戻る
example {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  constructor
  exact TextII.preimageImageOfInjective f hf.1 S
  exact TextII.imagePreimageOfSurjective f hf.2 T

-- 第16回 1. 合成写像の値の復習
example {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  rfl

-- 第16回 2. 命題16.1(1)：単射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  change g (f a) = g (f b) at hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid

-- 第16回 3. 命題16.1(2)：全射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change g (f a) = c
  rw [ha]
  exact hb

-- 第16回 4. 全単射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2

-- 第16回 5. 命題16.1(3)：合成が単射なら最初が単射
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp

-- 第16回 6. 命題16.1(4)：合成が全射なら最後が全射
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha

-- 第16回 7. 演習16.2：合成が全単射の場合
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2

-- 第16回 8. 中間集合の反例：合成は全単射
example : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  constructor
  intro a b hab
  cases a
  cases b
  rfl
  intro c
  cases c
  exact ⟨(), rfl⟩

-- 第16回 9. 中間集合の反例：最初は非全射
example : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  change false = true at ha
  cases ha

-- 第16回 10. 中間集合の反例：最後は非単射
example : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad

-- 第16回 11. 定義16.3：自然な射影
example {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  rfl

-- 第16回 12. 商写像は常に全射
example {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩

-- 第16回 13. Quotient.lift の計算規則
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  rfl

-- 第16回 14. 商型からの写像：代表元での値
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

-- 第16回 15. 命題16.4：商集合を通る写像の存在
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl

-- 第16回 16. 命題16.4：商集合を通る写像の一意性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  change H (TextII.projection s a) = f a
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  exact hv.symm

-- 第16回 17. 命題16.4：写像の一意存在
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH

-- 第16回 18. 商集合を通る写像の全射性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf

-- 第16回 19. 合同類への商写像
example (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  rfl

-- 第16回 20. 例16.5：法4の合同なら法2の合同
example (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring

-- 第16回 21. 例16.5：法2の商型の等号
example (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  change TextII.modRel 2 a b
  exact TextII.mod4To2Rel a b h

-- 第16回 22. 例16.5：法4から法2への写像
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  rfl

-- 第16回 23. 法4から法2への写像は全射
example : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)

-- 第16回 24. 反例の準備：法4で0と4は同値
example : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  change TextII.modRel 4 0 4
  refine ⟨-1, ?_⟩
  norm_num

-- 第16回 25. 反例の準備：法3で0と4は異なる
example : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega

-- 第16回 26. 例16.5：指定された法4から法3への写像は存在しない
example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq

-- 第16回 27. 演習16.6：商写像の単射性の特徴付け
example {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  constructor
  intro hi a b hab
  apply hi
  exact Quotient.sound hab
  intro h a b hab
  apply h a b
  exact Quotient.exact hab

-- 第16回 28. 補充：同じ値を取る入力の同値関係
example {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  rfl

-- 第16回 29. 補充：終域を像に変更する
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  rfl

-- 第16回 30. 補充：像への写像は代表元によらない
example {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h

-- 第16回 31. 補充：商型から像への写像の値
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  rfl

-- 第16回 32. 補充：商型から像への写像は単射
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  exact Quotient.sound heq

-- 第16回 33. 補充：商型から像への写像は全射
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha

-- 第16回 34. 総仕上げ：商集合と像の間の全単射
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f

-- 第17回 1. Fin n の元に含まれる範囲の証明
example (n : ℕ) (i : Fin n) : i.val < n := by
  exact i.isLt

-- 第17回 2. Fin 0 に元は存在しない
example : ¬ Nonempty (Fin 0) := by
  intro h
  rcases h with ⟨i⟩
  have hi : i.val < 0 := i.isLt
  omega

-- 第17回 3. Fin n は有限型
example (n : ℕ) : Finite (Fin n) := by
  infer_instance

-- 第17回 4. Fin n の要素数
example (n : ℕ) : Fintype.card (Fin n) = n := by
  simp only [Fintype.card_fin]

-- 第17回 5. 有限性から番号付けを得る
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  exact ⟨Fintype.equivFin α⟩

-- 第17回 6. 対応する元を除く：順方向の値
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  intro h
  exact x.property (e.injective h)

-- 第17回 7. 対応する元を除く：逆方向の値
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  intro h
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  rw [e.apply_symm_apply] at heq
  exact y.property heq

-- 第17回 8. 対応する元を除く：全単射の構成
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  rfl

-- 第17回 9. 対応する元を除く：左逆写像
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  apply Subtype.ext
  exact e.symm_apply_apply x.val

-- 第17回 10. 対応する元を除く：右逆写像
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  apply Subtype.ext
  exact e.apply_symm_apply y.val

-- 第17回 11. 番号を一つ除いて詰め直す
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  exact ⟨finSuccAboveEquiv p⟩

-- 第17回 12. 帰納法の準備：一つ小さい全単射
example (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  exact ⟨TextII.smallerFinEquiv m n e⟩

-- 第17回 13. 命題17.2：帰納法の基底段階
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)

-- 第17回 14. 命題17.2：両方が後続の場合
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h

-- 第17回 15. 命題17.2：帰納段階
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  intro n e
  cases n
  exact Fin.elim0 (e 0)
  exact TextII.finSizeSuccSucc m _ ih e

-- 第17回 16. 命題17.2：要素数の一意性
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  exact Nat.rec (motive := fun k => ∀ n : ℕ, (Fin k ≃ Fin n) → k = n) TextII.finSizeZero TextII.finSizeStep m

-- 第17回 17. 二つの番号付けの個数は等しい
example {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  exact TextII.finEquivSize m n (u.trans v.symm)

-- 第17回 18. 既存定理による要素数の一致
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  exact Fintype.card_congr e

-- 第17回 19. 部分集合の包含写像は単射
example {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  intro x y h
  apply Subtype.ext
  exact h

-- 第17回 20. 命題17.4：有限集合の部分集合は有限
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

-- 第17回 21. 部分集合の要素数は元の集合以下
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

-- 第17回 22. 真部分集合の包含写像は全射でない
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  apply Set.ext
  intro x
  constructor
  intro hx
  change True
  exact True.intro
  intro hx
  rcases hs x with ⟨y, hy⟩
  change y.val = x at hy
  rw [← hy]
  exact y.property

-- 第17回 23. 真部分集合の要素数は真に小さい
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  exact Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S) (TextII.inclusionInjective S) (TextII.inclusionNotSurj S hS)

-- 第17回 24. 補題17.3：番号の部分集合の番号付け
example (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  letI : Finite T := TextII.subsetFinite T
  letI : Fintype T := Fintype.ofFinite T
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  have hle := TextII.subsetCardLe T
  simp only [Fintype.card_fin] at hle
  exact hle
  intro hT
  have hlt := TextII.subsetCardLt T hT
  simp only [Fintype.card_fin] at hlt
  exact hlt

-- 第17回 25. 終域を像に変更した写像は全射
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

-- 第17回 26. 命題17.5：有限集合の像は有限
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

-- 第17回 27. 命題17.6：有限集合は真部分集合と全単射にならない
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  intro h
  rcases h with ⟨e⟩
  letI : Fintype α := Fintype.ofFinite α
  letI : Finite S := TextII.subsetFinite S
  letI : Fintype S := Fintype.ofFinite S
  have hlt := TextII.subsetCardLt S hS
  have heq := Fintype.card_congr e
  omega

-- 第17回 28. 正の自然数を二倍する
example (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  rfl

-- 第17回 29. 終域を正の偶数全体に変更する
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  rfl

-- 第17回 30. 例17.7：正の偶数への写像は単射
example : Function.Injective TextII.doubleToEvens := by
  intro a b hab
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  apply Subtype.ext
  change a.val = b.val
  omega

-- 第17回 31. 例17.7：正の偶数への写像は全射
example : Function.Surjective TextII.doubleToEvens := by
  intro y
  rcases y.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change 2 * n.val = y.val.val
  exact hn.symm

-- 第17回 32. 例17.7：正の自然数と正の偶数の全単射
example : Function.Bijective TextII.doubleToEvens := by
  constructor
  exact TextII.doubleEvensInjective
  exact TextII.doubleEvensSurjective

-- 第17回 33. 1 は正の偶数に属さない
example : TextII.posOne ∉ TextII.positiveEvens := by
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega

-- 第17回 34. 正の偶数全体は真部分集合
example : TextII.positiveEvens ≠ Set.univ := by
  intro h
  apply TextII.oneNotPositiveEven
  rw [h]
  exact Set.mem_univ TextII.posOne

-- 第17回 35. Dedekind無限なら無限
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective

-- 第17回 36. 正の自然数全体は無限である
example : Infinite TextII.PosNat := by
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1

-- 第17回 37. 演習17.8-A：三元集合と二元集合
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  intro h
  rcases h with ⟨e⟩
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  norm_num at heq

-- 第17回 38. 演習17.8-B：任意の相異なる三元の要素数
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab

-- 第17回 39. 演習17.8-B：三元集合と二元集合の間に全単射はない
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  simp only [Fintype.card_coe] at heq
  have hc := TextII.triplePairCards a b c hab hac hbc
  rcases hc with ⟨h3, h2⟩
  omega

-- 第17回 40. 演習17.9準備：像へ制限しても単射
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg (fun y : Set.range f => y.val) hab

-- 第17回 41. 演習17.9準備：像への全単射を作る
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

-- 第17回 42. 演習17.9：有限集合上の単射は全射
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

-- 第17回 43. 演習17.9：Fin n への適用
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  exact TextII.finiteSelfSurjective f hf

-- 第17回 44. 補充：自然数の後続写像は単射
example : Function.Injective Nat.succ := by
  intro a b hab
  omega

-- 第17回 45. 総仕上げ：自然数の後続写像は全射でない
example : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega

open Set

-- 第18回 第1問：濃度の一致の定義
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  rfl

-- 第18回 第2問：全単射の存在と全単射性
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact ⟨e, e.bijective⟩
  intro h
  rcases h with ⟨f, hf⟩
  exact ⟨Equiv.ofBijective f hf⟩

-- 第18回 第3問：命題18.2：反射性
example (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩

-- 第18回 第4問：命題18.2：対称性
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

-- 第18回 第5問：命題18.2：推移性
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩

-- 第18回 第6問：有限型：要素数の一致から濃度の一致
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm

-- 第18回 第7問：有限型：濃度と要素数の一致
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact Fintype.card_congr e
  intro h
  exact TextII.cardEqToSize h

-- 第18回 第8問：単射を構造としてまとめる
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩

-- 第18回 第9問：後続写像は単射を与える
example : TextII.SizeLE ℕ ℕ := by
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective

-- 第18回 第10問：定理18.3：出発点の定義
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  rfl

-- 第18回 第11問：定理18.3：次の段階の定義
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  rfl

-- 第18回 第12問：定理18.3：すべての段階の和集合
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n
  exact Set.mem_iUnion

-- 第18回 第13問：A* は合成写像について閉じている
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n
  exact ⟨a, hn, rfl⟩

-- 第18回 第14問：A* の外では g の原像が存在する
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  classical
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr

-- 第18回 第15問：条件分岐：A* の中での値
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  classical
  unfold TextII.sbMap
  rw [dif_pos ha]

-- 第18回 第16問：条件分岐：A* の外での値
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  classical
  unfold TextII.sbMap
  rw [dif_neg ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

-- 第18回 第17問：単射性の準備：両方とも中側
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq

-- 第18回 第18問：単射性の準備：両方とも外側
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h

-- 第18回 第19問：単射性の核心：中側と外側の衝突はない
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  intro heq
  rw [TextII.sbInside f g a ha] at heq
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  have hm := TextII.sbStarClosed f g a ha
  rw [hab] at hm
  exact hb hm

-- 第18回 第20問：定理18.3：構成した写像は単射
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  classical
  intro a b hab
  by_cases ha : a ∈ TextII.sbStar f g
  by_cases hb : b ∈ TextII.sbStar f g
  exact TextII.sbBothInside f g hf a b ha hb hab
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  by_cases hb : b ∈ TextII.sbStar f g
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  exact TextII.sbBothOutside f g a b ha hb hab

-- 第18回 第21問：全射性の準備：後続段階から一つ戻る
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq

-- 第18回 第22問：全射性の準備：g(b) が中側なら一つ戻れる
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  change g b ∉ Set.range g at hn
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn

-- 第18回 第23問：全射性の準備：g(b) が中側の場合
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq

-- 第18回 第24問：全射性の準備：g(b) が外側の場合
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb

-- 第18回 第25問：定理18.3：構成した写像は全射
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  classical
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb

-- 第18回 第26問：定理18.3：Schröder–Bernsteinの定理
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg

-- 第18回 第27問：自然数の例：A₀ は0だけ
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  apply Set.ext
  intro a
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  constructor
  intro h
  by_contra hn
  apply h
  exact ⟨a - 1, by omega⟩
  intro h ha
  rcases ha with ⟨b, hb⟩
  omega

-- 第18回 第28問：自然数の例：Aₙ₊₁ の形
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  apply Set.ext
  intro a
  change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)
  rw [ih]
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  omega
  intro ha
  refine ⟨2 * n, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  omega

-- 第18回 第29問：自然数の例：集合族を帰納法で求める
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = ({2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n

-- 第18回 第30問：自然数の例：A* の元は偶数
example (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  constructor
  intro ha
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  rw [TextII.succStageExample n] at hn
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  intro h
  rcases h with ⟨n, hn⟩
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  refine ⟨n, ?_⟩
  rw [TextII.succStageExample n]
  exact Set.mem_singleton_iff.mpr hn

-- 第18回 第31問：自然数の例：奇数は A* の外側
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega

-- 第18回 第32問：自然数の例：隣り合う二数を交換する
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  have ho := TextII.succOddOutside n
  constructor
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  omega

-- 第18回 第33問：半開区間から閉区間への単射
example : Function.Injective TextII.halfToClosed := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

-- 第18回 第34問：縮小写像の値が半開区間に属する
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]

-- 第18回 第35問：閉区間から半開区間への単射
example : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  change a.val = b.val
  linarith

-- 第18回 第36問：半開区間と閉区間の濃度は等しい
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

-- 第18回 第37問：濃度の比較：反射性
example (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h

-- 第18回 第38問：濃度の比較：推移性
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective

-- 第18回 第39問：濃度の比較：反対称性に対応する性質
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  rcases hab with ⟨f⟩
  rcases hba with ⟨g⟩
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

-- 第18回 第40問：濃度の一致なら二方向の単射が存在する
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  rcases h with ⟨e⟩
  constructor
  exact TextII.sizeLEOfInj e e.injective
  exact TextII.sizeLEOfInj e.symm e.symm.injective

-- 第18回 第41問：濃度の一致と二方向の大小
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  constructor
  exact TextII.sameSizeToLE
  intro h
  exact TextII.sizeLEAntisymm h.1 h.2

-- 第18回 第42問：有限型の大小：番号の包含写像
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun x : Fin n => x.val) hab

-- 第18回 第43問：有限型：要素数の大小から濃度の大小
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab

-- 第18回 第44問：有限型：濃度の大小と要素数の大小
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨f⟩
  exact Fintype.card_le_of_injective f f.injective
  intro h
  exact TextII.cardLEToSize h

-- 第18回 第45問：有限型：濃度の狭義不等式
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega

-- 第18回 第46問：演習18.5-A：正の自然数から整数への単射
example : Function.Injective TextII.posToInt := by
  intro a b hab
  apply Subtype.ext
  change (a.val : ℤ) = (b.val : ℤ) at hab
  omega

-- 第18回 第47問：演習18.5-B：符号化の値は正
example (z : ℤ) : 0 < TextII.intCode z := by
  by_cases hz : 0 ≤ z
  unfold TextII.intCode
  rw [if_pos hz]
  omega
  unfold TextII.intCode
  rw [if_neg hz]
  omega

-- 第18回 第48問：演習18.5-B：整数の符号化は単射
example : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_neg ha, if_neg hb] at hab
  omega

-- 第18回 第49問：演習18.5-B：型変換で値は失われない
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

-- 第18回 第50問：演習18.5-B：自然数に変換しても正
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega

-- 第18回 第51問：演習18.5-B：正の自然数の値を整数で読む
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z
  exact TextII.intCodeCast z

-- 第18回 第52問：演習18.5-B：整数から正の自然数への単射
example : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h

-- 第18回 第53問：演習18.5：自然数と整数の濃度は等しい
example : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

open Set

example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  exact countable_iff_exists_injective α

example : Countable (Fin 3) := by
  apply (countable_iff_exists_injective (Fin 3)).mpr
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  intro a b hab
  apply Fin.ext
  exact hab

example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  apply (countable_iff_exists_injective α).mpr
  refine ⟨g ∘ f, ?_⟩
  exact TextII.compInjective f g hf hg

example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  change Countable ↥S
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  rfl

example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective

example (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  constructor
  intro hc
  letI : Countable α := hc
  rcases finite_or_infinite α with hf | hi
  left
  exact hf
  right
  letI : Infinite α := hi
  exact TextII.countablyInfiniteOfCountable α
  intro h
  rcases h with hf | hi
  letI : Finite α := hf
  infer_instance
  exact TextII.countablyInfiniteCountable α hi

example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  by_cases hz : 0 < z
  unfold TextII.intRankZ
  rw [if_pos hz]
  omega
  unfold TextII.intRankZ
  rw [if_neg hz]
  omega

example : TextII.intRank (-2) = 4 := by
  decide

example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

example : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab
  omega

example : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h

example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, if_neg hz] at h
  omega

example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, if_pos hz] at h
  omega

example : Function.Surjective TextII.intRank := by
  intro k
  by_cases hk : k % 2 = 0
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

example : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩

example : TextII.tri 4 = 10 := by
  rfl

example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring

example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n

example : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega

example : TextII.diagCode (1, 2) = 7 := by
  rfl

example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht
  change TextII.tri (a + b) + a < TextII.tri (c + d) + c
  omega

example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  by_contra hn
  by_cases hl : a + b < c + d
  have ht := TextII.diagSeparated a b c d hl
  omega
  have hg : c + d < a + b := by omega
  have ht := TextII.diagSeparated c d a b hg
  omega

example : Function.Injective TextII.diagCode := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hs := TextII.diagSame a b c d h
  change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  subst c
  subst d
  rfl

example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  change TextII.tri (a + 0) + a = k at h
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  change TextII.tri a + (a + 1) = k + 1
  omega

example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  change TextII.tri (a + (b + 1)) + a = k at h
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega

example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

example : Function.Surjective TextII.diagCode := by
  intro k
  exact Nat.rec (motive := fun n => ∃ p : ℕ × ℕ, TextII.diagCode p = n) ⟨(0, 0), rfl⟩ TextII.diagSurjStep k

example : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩

example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)

example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn

example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  intro a b hab
  have h := congrArg e hab
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  exact h

example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)

example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  change Countable ↥(Set.range f)
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  constructor
  intro hc
  letI : Countable α := hc
  exact exists_surjective_nat α
  intro h
  rcases h with ⟨e, he⟩
  exact TextII.countableFromEnumeration e he

example : ¬ Nonempty (ℕ → Fin 0) := by
  intro h
  rcases h with ⟨e⟩
  exact Fin.elim0 (e 0)

example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property

example (r : TextII.PosRat) : 0 < r.val.num := by
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  by_contra hn
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  rw [Rat.num_div_den] at hbad
  exact (not_le_of_gt r.property) hbad

example : Function.Surjective TextII.posFraction := by
  intro r
  have hn := TextII.posRatNumPos r
  have hp : 0 < r.val.num.toNat := by omega
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  apply Subtype.ext
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  rw [hcq]
  exact Rat.num_div_den r.val

example : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj

example : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r

example : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj

example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h

example : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  linarith
  linarith

example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA

example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  intro x
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  apply Subtype.ext
  rfl

example : Function.Injective TextII.block3 := by
  intro p q h
  rcases p with ⟨a, r⟩
  rcases q with ⟨b, s⟩
  change 3 * a + r.val = 3 * b + s.val at h
  have hr : r.val < 3 := r.isLt
  have hs : s.val < 3 := s.isLt
  have hab : a = b := by omega
  have hrs : r.val = s.val := by omega
  have he : r = s := Fin.ext hrs
  subst b
  subst s
  rfl

example : Function.Surjective TextII.block3 := by
  intro m
  have hm : m % 3 < 3 := by omega
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  change 3 * (m / 3) + m % 3 = m
  omega

example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  apply Set.ext
  intro r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

example : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h

example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r

example : Countable ℚ := by
  exact Function.Surjective.countable TextII.commonEnumerationSurj

open scoped Topology BigOperators

/-! 第20回：非可算集合 -/

example (n : ℕ) : TextII.zeroSeq n = false := by
  rfl

example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  constructor
  decide
  decide

example : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩

example (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)

example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  exact TextII.exercise20_3 f n hn

example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm

example : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf

example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)

example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]

example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

example : Summable TextII.weight := by
  exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable

example (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity

example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1

example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)
  rw [mul_one] at h
  exact h

example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable

example : (∑' n : ℕ, TextII.weight n) = 1 := by
  change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1
  rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  norm_num

example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  constructor
  exact tsum_nonneg (TextII.termNonneg s)
  have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable
  rw [TextII.weightSum] at h
  exact h

example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  rfl

example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring

example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  rw [tsum_congr (TextII.termShift s)]
  exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))

example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  change (∑' n : ℕ, TextII.bitTerm s n) = _
  rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight]

example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2
  rw [TextII.headTail s, h]
  change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3
  linarith

example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).1
  rw [TextII.headTail s, h]
  change (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)
  linarith

example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith

example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl

example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  linarith

example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n

example : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h

example : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

example : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  exact TextII.ternaryInj heq

example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

example : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

example : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  apply Set.ext
  intro x
  change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]

example : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  rfl

example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  apply Set.ext
  intro n
  simp [TextII.bitsToSet, TextII.setToBits]

example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  exact ⟨TextII.bitsSetEquiv⟩

example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  apply Set.ext
  intro n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide

example : ¬ Countable (Set ℕ) := by
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable

universe cantorU

/-! 第21回：Cantorの定理 -/

example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  change A ⊆ A
  intro x hx
  exact hx

example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl

example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp

example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp

example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm

example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  change a ∈ ({a} : Set α)
  exact Set.mem_singleton_iff.mpr rfl

example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  change a ∈ ({b} : Set α) at ha
  exact Set.mem_singleton_iff.mp ha

example (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩

example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

example (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α

example : Nonempty (Set Empty) := by
  exact ⟨(∅ : Set Empty)⟩

example (S : Set Empty) : S = ∅ := by
  apply Set.ext
  intro x
  cases x

example : TextII.SizeLT Empty (Set Empty) := by
  exact TextII.cantorStrict Empty

example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x

example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  exact TextII.cantorStrict (Set α)

example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  exact TextII.cantorStrict (Set (Set α))

example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩

example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  exact TextII.cantorSingletonInj

example : ¬ Nonempty (Bool ≃ Set Bool) := by
  exact TextII.cantorNoEquiv Bool

example : Fintype.card Bool = 2 := by
  decide

example : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

example : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega

example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  classical
  unfold TextII.cantorDecode
  rw [dif_neg hx]

example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  classical
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dif_pos hex]
  apply hi
  exact Classical.choose_spec hex

example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective

/-! 第22回：素朴な集合論の限界 -/

example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl

example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  change x ∈ A ∧ P x at hx
  exact hx.1

example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  apply (TextII.memRestrictSet A P x).mpr
  exact ⟨hx, hp⟩

example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  norm_num

example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  norm_num

example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  norm_num

example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  rfl

example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  rfl

example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  change TextII.graphOf f ⊆ (Set.univ : Set (α × β))
  intro p hp
  exact True.intro

example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R

example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h

example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR

example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)

example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex

example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl

example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x

example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1

example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR

example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h

example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi

example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR

example : TextII.toyMem false true := by
  change false = false ∧ true = true
  exact ⟨rfl, rfl⟩

example (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]

example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1

example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)

example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  have hp : E R R := hi.mpr hn
  exact hn hp

/-! 第23回：ZFCの公理を眺める -/

example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h

example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  apply Set.ext
  exact h

example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  apply hExt A B
  intro x
  constructor
  intro hx
  exact False.elim (hA x hx)
  intro hx
  exact False.elim (hB x hx)

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  rcases hPair a b with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  constructor
  exact (hC a).mpr (Or.inl rfl)
  exact (hC b).mpr (Or.inr rfl)

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  rcases (hC x).mp hx with ha | ha
  exact ha
  exact ha
  intro hx
  exact (hC x).mpr (Or.inl hx)

example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  rcases (hC D).mp hDC with hDA | hDB
  left
  rw [hDA] at hxD
  exact hxD
  right
  rw [hDB] at hxD
  exact hxD

example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  apply (hS x).mpr
  rcases hx with hxA | hxB
  refine ⟨A, ?_, hxA⟩
  exact (hC A).mpr (Or.inl rfl)
  refine ⟨B, ?_, hxB⟩
  exact (hC B).mpr (Or.inr rfl)

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  rcases hPair A B with ⟨C, hC⟩
  rcases hUnion C with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro x
  constructor
  intro hx
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  intro hx
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx

example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A

example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl

example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1

example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR

example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A

example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A

example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hSep A with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x hx
  have hn : x ≠ x := ((he x).mp hx).2
  exact hn rfl

example {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy

example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x

example {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  rcases hRep A h with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro y
  constructor
  intro hy
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  rw [hyx]
  exact hx
  intro hy
  exact (hB y).mpr ⟨y, hy, rfl⟩

example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  refine ⟨f '' A, ?_⟩
  intro y
  rfl

example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl

example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩

example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩

example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact TextII.emptyExistsFromSeparation E I hSep

example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he

example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  intro hxx
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr rfl
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  have hzx : z = x := (hC z).mp hzC
  subst z
  exact hz x hxx hxC

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  subst z
  exact hz y hyx hyC
  subst z
  exact hz x hxy hxC

example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy

example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA

example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  intro x hx
  rcases (hX x).mp hx with ⟨n, hn⟩
  refine ⟨s (n + 1), ?_, ?_⟩
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  rw [hn]
  exact hStep n

example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp

example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h

example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)

example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Or.inl rfl

/-! 第24回：選択公理 -/

example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i

example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  intro i
  cases i
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  intro he
  rcases he with ⟨c, hc⟩
  have hi : c i ∈ A i := hc i
  rw [h] at hi
  exact hi

example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨fun i => Empty.elim i, ?_⟩
  intro i
  exact Empty.elim i

example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)

example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h

example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩

example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  change c i ∈ A i
  exact hc i

example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i

example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  intro i
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  rw [Fin.cases_zero]
  exact hx
  intro j
  rw [Fin.cases_succ]
  exact hc j

example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  intro A hA
  rcases hA 0 with ⟨x, hx⟩
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  refine ⟨Fin.cases x c, ?_⟩
  exact TextII.choiceConsValid n A x c hx hc

example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n

example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx

example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
  constructor
  linarith
  linarith

example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA

example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  change n ∈ ({n, n + 1} : Set ℕ)
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

example : Function.Injective TextII.adjacentFamily := by
  intro n m h
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  rw [h] at hn
  rw [← h] at hm
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  omega

example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega

example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  change 0 < m ∧ m ≤ 1 at hm
  change 0 < m / 2 ∧ m / 2 ≤ 1
  constructor
  linarith [hm.1]
  linarith [hm.2]

example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  change 0 < m ∧ m ≤ 1 at hm
  linarith [hm.1]

example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1
  constructor
  linarith [hm]
  linarith [hbound.2]

example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith

example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  change (∅ : Set (Fin 3)) ≠ Set.univ
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx

example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY

example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX

example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne

example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)

example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound

example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))

example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1

example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba

example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA

example {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  intro a b ha hb
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  apply Set.mem_singleton_iff.mpr
  rw [ha0, hb0, add_zero]
  intro r a ha
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  apply Set.mem_singleton_iff.mpr
  rw [ha0, mul_zero]
  intro h1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩

example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  rcases hC.total hI hJ with hIJ | hJI
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J

example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.idealUnionZero C hP hne
  intro a b ha hb
  exact TextII.idealUnionAdd C hP hC a b ha hb
  intro r a ha
  exact TextII.idealUnionMul C hP r a ha
  exact TextII.idealUnionNotOne C hP

example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h5 := h.2.1 2 3 h2 h3
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  norm_num at h5

example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)

example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  change ∃ M : Set R, Maximal (fun X => X ∈ (TextII.properIdeals : Set (Set R))) M
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound

/-! 第25回：自然数を集合から作る -/

example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl

example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  change E (TextII.oneOf z s) (s (TextII.oneOf z s))
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hNo (TextII.threeOf z s)
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  rcases h with h0 | h1 | h2
  exact Or.inl (Or.inl h0)
  exact Or.inl (Or.inr h1)
  exact Or.inr h2

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro hI
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  exact TextII.threeNotMember E z s hz hs hNo h3

example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  constructor
  intro x hx
  exact hx
  exact hI

example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  constructor
  intro hx J hJI hJ
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  intro hx
  apply Set.mem_sInter.mpr
  intro J hJ
  exact hx J hJ.1 hJ.2

example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1

example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I (s x)).mpr
  intro J hJI hJ
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  exact hJ.2 x hxJ

example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  constructor
  exact TextII.omegaZero z s I
  intro x hx
  exact TextII.omegaSucc z s I x hx

example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  change x ∈ I ∧ x ∈ K at hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1

example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  intro x hx
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  exact h.2

example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  apply Set.Subset.antisymm
  exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)
  exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)

example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA

example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1

example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)
  intro n hn
  rw [← heq] at hn
  exact hn.2

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  intro x hx
  rcases (hs n x).mp hx with hm | heq
  exact ih x hm
  rw [heq]
  exact hn

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs

example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  intro x hx
  rcases hx with ha | heq
  exact (hSub ha).1
  rw [heq]
  exact TextII.omegaZero z s I

example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  constructor
  exact Or.inr rfl
  intro n hn
  rcases hn with ha | heq
  exact Or.inl (hStep n ha)
  rw [heq]
  exact Or.inl h1

example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)
  apply Set.Subset.antisymm
  exact hSub
  intro x hx
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  rw [← heq] at hxO
  rcases hxO with ha | hz
  exact ha
  exact False.elim (hx.2 hz)

example : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega

example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega

example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx

example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  rcases (hs y x).mp hx with hm | heq
  exact hm
  exact False.elim (hne heq)

example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  intro x y h
  classical
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  exact hCycle x y ⟨hxy, hyx⟩

example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y

example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n

example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact TextII.succInjective h

example (n : ℕ) : TextII.addRec n 0 = n := by
  rfl

example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl

example : TextII.addRec 2 2 = 4 := by
  change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]

example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]

example (n k : ℕ) : TextII.addRec n k = n + k := by
  exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k

example : TextII.intRel (3, 1) (5, 3) := by
  change 3 + 3 = 1 + 5
  norm_num

example (p : TextII.IntPair) : TextII.intRel p p := by
  change p.1 + p.2 = p.2 + p.1
  exact Nat.add_comm p.1 p.2

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  change p.1 + q.2 = p.2 + q.1 at h
  change q.1 + p.2 = q.2 + p.1
  omega

example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  change p.1 + q.2 = p.2 + q.1 at hpq
  change q.1 + r.2 = q.2 + r.1 at hqr
  change p.1 + r.2 = p.2 + r.1
  omega

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h

example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h

example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample

example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  change 0 + 5 = 3 + 2
  norm_num

example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  change p.1 + p'.2 = p.2 + p'.1 at hp
  change q.1 + q'.2 = q.2 + q'.1 at hq
  change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)
  omega

example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl

example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  change 7 + 0 = 2 + 5
  norm_num

example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  change p.1 + p'.2 = p.2 + p'.1 at h
  change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)
  have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring
  have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring
  rw [hl, hr, h]

example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2
  ring
  change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1
  ring

example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  exact TextII.intMulLeft p p' q hp
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  exact TextII.intMulLeft q q' p' hq

example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  change p.1 + q.2 = p.2 + q.1 at h
  change p.2 + q.1 = p.1 + q.2
  exact h.symm

example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl

example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property

example (p : TextII.RatPair) : TextII.ratRel p p := by
  change p.1 * p.2.val = p.2.val * p.1
  ring

example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  change p.1 * q.2.val = p.2.val * q.1 at h
  change q.1 * p.2.val = q.2.val * p.1
  linear_combination -h

example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  change p.1 * q.2.val = p.2.val * q.1 at hp
  change q.1 * r.2.val = q.2.val * r.1 at hq
  change p.1 * r.2.val = p.2.val * r.1
  apply mul_right_cancel₀ q.2.property
  linear_combination r.2.val * hp + p.2.val * hq

example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num

example : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num

example : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num

example : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he

example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)
  linear_combination (q.2.val ^ 2) * hp

example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)
  linear_combination (p.2.val ^ 2) * hq

example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq

example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)
  linear_combination (q.1 * q.2.val) * hp

example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.1)
  linear_combination (p.1 * p.2.val) * hq

example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq

example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num

example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num

example (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  change |a - a| < ε
  simp only [sub_self, abs_zero]
  exact hε

example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp only [sub_self, abs_zero]
  exact hε

example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm (r.val n) (q.val n)]
  exact hN n hn

example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith

example (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  intro ε hε
  have hh : 0 < ε / 2 := by linarith
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h

example (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < (n : ℚ) + 1 := by positivity
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  rw [abs_of_nonneg hpos]
  unfold TextII.recip
  apply (div_lt_iff₀ hd).mpr
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

example : TextII.RatCauchy TextII.nearOne := by
  intro ε hε
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m n hm hn
  have ha := hN m hm
  have hb := hN n hn
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  rw [he]
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  rw [sub_zero, zero_sub, abs_neg] at ht
  linarith

example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn

example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel

example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  change |q - r| < |q - r| at he
  exact (lt_irrefl _) he

example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith

example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  change ¬ r < r
  exact lt_irrefl r

example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  change x < r at hx
  change y < r
  exact lt_trans hy hx

example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith

example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩

example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2

example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  change y ≤ r at hy
  exact (not_lt_of_ge hy) hlt

example : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2
  left
  exact le_refl 0

example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)
  norm_num

example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  change y ≤ 0 ∨ y ^ 2 < 2
  by_cases h : y ≤ 0
  exact Or.inl h
  right
  have hx0 : 0 < x := by linarith
  have hs := hx.resolve_left (not_le_of_gt hx0)
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith

example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  intro q hq
  change q ≤ 0 ∨ q ^ 2 < 2 at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs

example : TextII.IsCut TextII.sqrtCut := by
  exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩

example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  rcases hx with h | h
  linarith
  by_contra hn
  have hlt : s < x := lt_of_not_ge hn
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  have hd := TextII.sqrtStepDiff s hs
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := TextII.sqrtStepSquare s hs
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact ⟨hp, by linarith, by linarith⟩

example (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  intro h
  rcases h with ⟨s, hs⟩
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  have hp : 0 < s := by linarith
  by_cases hlt : s ^ 2 < 2
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  exact (not_lt_of_ge (hs.2 hub)) hlt'

example : Function.Injective TextII.natToMyInt := by
  intro n m h
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  change n + 0 = 0 + m at hr
  omega

example : Function.Injective TextII.intToMyRat := by
  intro a b h
  change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  change a * 1 = 1 * b at hr
  simp only [mul_one, one_mul] at hr
  exact hr

example : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr

example (n : ℤ) : (n + 1) - 1 = n := by
  omega

example (n : ℤ) : (n - 1) + 1 = n := by
  omega

example : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective

example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n

example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  intro h
  have h0 := h 0 0
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  norm_num at h0

example : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega

example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega

example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y
  exact TextII.shiftOrderIff x y

example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  refine ⟨?_, ?_, ?_⟩
  intro x
  rfl
  intro x y hxy hyx
  exact hxy
  intro x y z hxy hyz
  exact Eq.trans hxy hyz

example : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl

example : TextII.RelAntisymm TextII.chainOrder := by
  intro x y hxy hyx
  rcases hxy with he | ⟨hx, hy⟩
  exact he
  rcases hyx with he | ⟨hyf, hxt⟩
  exact he.symm
  have hbad : false = true := hx.symm.trans hxt
  cases hbad

example : TextII.RelTrans TextII.chainOrder := by
  intro x y z hxy hyz
  rcases hxy with he | ⟨hx, hy⟩
  subst x
  exact hyz
  rcases hyz with he | ⟨hyf, hz⟩
  subst z
  exact Or.inr ⟨hx, hy⟩
  have hbad : true = false := hy.symm.trans hyf
  cases hbad

example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  intro x y hxy
  change x = y at hxy
  change x = y ∨ (x = false ∧ y = true)
  exact Or.inl hxy

example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  change false = true at hbad
  cases hbad

example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hyx : y < x := lt_of_not_ge hn
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  have he : f x = f y := le_antisymm hxy hfyx
  have heq : x = y := hf he
  exact hn (le_of_eq heq)

example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv

example : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num

example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  rcases x.property with ⟨m, hm⟩
  rcases y.property with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  ring

example : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  change 2 * m = 2 * n at hv
  omega

example : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change 2 * n = z.val
  exact hn.symm

example : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj

example : TextII.PreservesAdd TextII.evenDouble := by
  intro m n
  apply Subtype.ext
  change 2 * (m + n) = 2 * m + 2 * n
  ring

example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  intro u v
  apply e.injective
  rw [h (e.symm u) (e.symm v)]
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  change TextII.PreservesAdd TextII.evenDouble
  exact TextII.evenDoubleAdd

example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n

example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he

example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega

example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  rcases hs y with ⟨n, hn⟩
  have he := hm 1 n
  rw [one_mul, hn] at he
  exact he.symm

example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  change (f 1).val * 2 = 2 at he
  have hone : (f 1).val = 1 := by omega
  have hev := (f 1).property
  rw [hone] at hev
  exact TextII.oneNotEven hev

example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm

example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega

example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  rcases hs y with ⟨x, hx⟩
  have hax : a ≤ x := ha x
  have hfx : f a ≤ f x := hm hax
  rw [hx] at hfx
  exact hfx

example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega

example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2

example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.exercise18_5
  exact TextII.noOrderBijection

example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩

example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩

example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩

example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb, hc⟩
  exact ⟨⟨ha, hb⟩, hc⟩
  intro hx
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨ha, hb, hc⟩

example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith

example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h he
  rcases he with ⟨x, hx⟩
  exact h x hx

example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have he : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf he
  subst t
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

example {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  intro a b hab
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  rcases hy with ⟨x, hx, _⟩
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  exact hxa.symm.trans hxb

example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T

example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  change f x ∈ T at hx
  rw [hxy] at hx
  exact hx

example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.reviewImagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, hxy⟩
  refine ⟨x, ?_, hxy⟩
  change f x ∈ T
  rw [hxy]
  exact hy

example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  intro y
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  rw [← h Set.univ] at hy
  rcases hy with ⟨x, _, hxy⟩
  exact ⟨x, hxy⟩

example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T

example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  constructor
  intro h
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  rw [h] at ha
  exact ha
  intro hab
  ext x
  change r x a ↔ r x b
  constructor
  intro hxa
  exact hr.trans hxa hab
  intro hxb
  exact hr.trans hxb (hr.symm hab)

example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  cases b
  change 0 < 2 * n - 1
  omega
  change 0 < 2 * n
  omega

example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  cases b <;> cases c
  change 2 * n - 1 = 2 * m - 1 at h
  exact ⟨by omega, rfl⟩
  change 2 * n - 1 = 2 * m at h
  omega
  change 2 * n = 2 * m - 1 at h
  omega
  change 2 * n = 2 * m at h
  exact ⟨by omega, rfl⟩

example : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2

example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < y.val / 2 := by omega
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  apply Subtype.ext
  change 2 * (y.val / 2) = y.val
  omega

example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < (y.val + 1) / 2 := by omega
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  apply Subtype.ext
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  omega

example : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h

example : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

example (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance

example : Countable TextII.BinaryWords := by
  infer_instance

example : TextII.binaryCode [false, true] = 5 := by
  rfl

example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  cases b
  change 0 < 2 * TextII.binaryCode l + 1
  omega
  change 0 < 2 * TextII.binaryCode l + 2
  omega

example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  cases b <;> cases c
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h
  exact ⟨rfl, by omega⟩
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h
  exact ⟨rfl, by omega⟩

example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  intro r h
  rcases r with _ | ⟨b, r⟩
  rfl
  have hp := TextII.binaryCodeConsPos b r
  change 0 = TextII.binaryCode (b :: r) at h
  omega

example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  intro r h
  rcases r with _ | ⟨c, r⟩
  have hp := TextII.binaryCodeConsPos b l
  change TextII.binaryCode (b :: l) = 0 at h
  omega
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  have hl := ih r ht
  rw [hbc, hl]

example : Function.Injective TextII.binaryCode := by
  intro l r h
  exact List.rec (motive := fun l => ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) TextII.binaryCodeNil TextII.binaryCodeStep l r h

example : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable

example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable

example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  have hp : E R R := hself.mpr hmem
  exact hmem hp

example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  apply Quotient.sound
  change 6 + 0 = 6 + 0
  norm_num

example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  apply Quotient.sound
  change 11 + 3 = 14 + 0
  norm_num

example (n : ℤ) : -(-n) = n := by
  ring

example : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective

example : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring

example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n

example : ¬ Monotone (fun n : ℤ => -n) := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  change -(0 : ℤ) ≤ -1 at he
  norm_num at he

example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩

example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

example : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01

example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  apply Set.ext
  intro p
  rcases p with ⟨a,b⟩
  cases a
  change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C
  simp

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  change f a = f b at hxy
  exact Quotient.sound (hf a b hxy)

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  ext y
  constructor
  intro hy
  rcases hy with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
  intro hy
  rcases hy with ⟨a,ha⟩
  exact ⟨TextII.projection s a,ha⟩

example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg (fun y : Set.range f => y.val) h

example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h

example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f

example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f

example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl

example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  change S.toList.toFinset = S
  exact Finset.toList_toFinset S

example (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance

example (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable

example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  change (S.property.toFinset : Set α) = S.val
  exact Set.Finite.coe_toFinset S.property

example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he

example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable

example : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg (fun p : ℝ × ℝ => p.1) h

example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

example : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration

example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩

example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]

example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]

example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

example : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

example : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he

example : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

example : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h

example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

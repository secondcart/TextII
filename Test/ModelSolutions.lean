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

-- 1.1 真な命題：2 + 3 = 5
example : (2 : ℕ) + 3 = 5 := by
  norm_num

-- 1.2 偽な命題：7は偶数ではない
example : ¬ Even (7 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- 1.3 PropとBoolを区別する
example : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  constructor
  decide
  decide

-- 1.4 反例：「すべての素数は奇数である」を否定する
example : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  intro h
  have hp : Nat.Prime 2 := Nat.prime_two
  have ho : Odd (2 : ℕ) := h 2 hp
  rcases ho with ⟨k, hk⟩
  omega

-- 1.5 命題関数に値を代入する
example : SquareNonnegative (-3) := by
  unfold SquareNonnegative
  norm_num

-- 1.6 同じ命題関数でも真偽は変わる
example : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  constructor
  unfold SquareGreaterThanOne
  norm_num
  unfold SquareGreaterThanOne
  norm_num

-- 1.7 実数xを固定した命題
example (x : ℝ) : SquareNonnegative x := by
  unfold SquareNonnegative
  exact sq_nonneg x

-- 1.8 全称量化で変数を束縛する
example : ∀ x : ℝ, SquareNonnegative x := by
  intro x
  unfold SquareNonnegative
  exact sq_nonneg x

-- 1.9 自由変数yと束縛変数x
example (y : ℝ) : HasGreater y := by
  unfold HasGreater
  use y + 1
  linarith

-- 1.10 束縛変数の名前を変えてもよい
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  constructor
  intro h
  intro x
  exact h x
  intro h
  intro x
  exact h x

-- 1.11 変数捕獲：名前を変えると意味が変わる例
example : ¬ (∃ y : ℝ, y > y) := by
  intro h
  rcases h with ⟨y, hy⟩
  linarith

-- 1.12 命題変数PとQ
example (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.1

-- 1.13 命題関数PとQ
example (P Q : ℝ → Prop) :
    (∀ x, P x ∧ Q x) → ∀ x, P x := by
  intro h
  intro x
  have hx : P x ∧ Q x := h x
  exact hx.1

-- 1.14 演習：11は素数である
example : Nat.Prime 11 := by
  decide

-- 1.15 演習：すべての実数で平方＋1は正
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  intro x
  nlinarith [sq_nonneg x]

-- 1.16 演習：平方が9/4になる有理数が存在する
example : ∃ x : ℚ, x ^ 2 = 9 / 4 := by
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num

-- 2.1 否定の定義と矛盾
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  change (P ∧ ¬ P) → False
  intro h
  rcases h with ⟨hp, hnp⟩
  apply hnp
  exact hp

-- 2.2 命題関数と連言
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  unfold TextII.inside
  constructor
  exact h₀
  exact h₁

-- 2.3 連言から選言を導く
example (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  rcases h with ⟨hp, hq⟩
  left
  exact hp

-- 2.4 選言を場合分けする
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq

-- 2.5 両方真でも選言は真
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  have he : Even (6 : ℤ) := ⟨3, by norm_num⟩
  constructor
  exact he
  constructor
  refine ⟨2, ?_⟩
  norm_num
  left
  exact he

-- 2.6 排中律と by_cases の仕組み
example (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

-- 2.7 De Morganの法則：連言の否定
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

-- 2.8 De Morganの法則：選言の否定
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

-- 2.9 真理値表をLeanで再現する
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  by_cases hp : P
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]

-- 2.10 開区間の外側を表す
example (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  rw [not_lt, not_lt]

-- 2.11 反例：連言の否定から二つの否定が従うか
example : ¬ (∀ n : ℤ, ¬ (Even n ∧ 3 ∣ n) → (¬ Even n ∧ ¬ (3 ∣ n))) := by
  intro h
  have h3 : ¬ (3 ∣ (2 : ℤ)) := by norm_num
  have hNotBoth : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) := by simp [h3]
  have hbad := h 2 hNotBoth
  apply hbad.1
  refine ⟨1, ?_⟩
  norm_num

-- 2.12 演習：偶数かつ3の倍数
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  constructor
  exact he
  exact h3

-- 2.13 演習：偶数または3の倍数
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  rcases h with ⟨he, h3⟩
  right
  exact h3

-- 2.14 演習：4の倍数でも9の倍数でもないことを示す
example (n : ℤ) (h : ¬ (Even n ∨ 3 ∣ n)) : ¬ (4 ∣ n ∨ 9 ∣ n) := by
  rw [TextII.deMorganOr] at h
  rw [TextII.deMorganOr]
  constructor
  intro h4
  apply h.1
  rcases h4 with ⟨k, hk⟩
  refine ⟨2 * k, ?_⟩
  omega
  intro h9
  apply h.2
  rcases h9 with ⟨k, hk⟩
  refine ⟨3 * k, ?_⟩
  omega

-- 2.15 演習：6の倍数でない整数と連言の否定
example (n : ℤ) (h : ¬ (6 ∣ n)) : ¬ Even n ∨ ¬ (3 ∣ n) := by
  rw [← TextII.deMorganAnd]
  intro hboth
  apply h
  rcases hboth with ⟨he, h3⟩
  rcases he with ⟨k, hk⟩
  omega

-- 2.16 分配法則
example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  intro h
  rcases h with ⟨hp, hqr⟩
  rcases hqr with hq | hr
  left
  exact ⟨hp, hq⟩
  right
  exact ⟨hp, hr⟩
  intro h
  rcases h with hpq | hpr
  rcases hpq with ⟨hp, hq⟩
  exact ⟨hp, Or.inl hq⟩
  rcases hpr with ⟨hp, hr⟩
  exact ⟨hp, Or.inr hr⟩

-- 3.1 偽の仮定を持つ含意
example : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  intro h
  exfalso
  norm_num at h

-- 3.2 含意の結論そのものは偽
example : ¬ Even (3 : ℤ) := by
  rw [Int.even_iff]
  norm_num

-- 3.3 含意を選言で表す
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

-- 3.4 含意の否定を導く
example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  rw [TextII.impAsOr P Q]
  rw [TextII.deMorganOr (¬ P) Q]
  rw [Classical.not_not]

-- 3.5 元の命題と対偶の同値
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

-- 3.6 反例：逆は真とは限らない
example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  intro h
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  norm_num at h4

-- 3.7 必要条件と十分条件：4の倍数ならば偶数
example : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring

-- 3.8 同値から順方向を取り出す
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  apply h.mp
  exact hp

-- 3.9 二つの同値をつなぐ
example (P Q R : Prop) (h : P ↔ Q) (k : R ↔ Q) (hp : P) : R := by
  apply k.mpr
  apply h.mp
  exact hp

-- 3.10 同値と双方向の含意
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  constructor
  exact h.mp
  exact h.mpr
  intro h
  rcases h with ⟨hpq, hqp⟩
  exact ⟨hpq, hqp⟩

-- 3.11 対偶の定理を具体的な整数に使う
example (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  exact TextII.evenOfFour n

-- 3.12 「偶数の平方は偶数」とその対偶
example (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  rw [even_iff_two_dvd, even_iff_two_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2
  rw [hk]
  ring

-- 3.13 逆を対偶で示す　平方が偶数なら元も偶数
example (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring

-- 3.14 十分条件の証明
example (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  use 4 * k ^ 2
  rw [hk]
  ring

-- 3.15 必要条件ではない
example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  intro h
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  norm_num at h4

-- 3.16 必要十分条件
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

-- 3.17 反例で区別する含意の裏と否定
example : ¬ (∀ n : ℤ, ¬ (4 ∣ n) → ¬ Even n) := by
  intro h
  have hn4 : ¬ (4 ∣ (2 : ℤ)) := by norm_num
  apply h 2 hn4
  exact ⟨1, rfl⟩

-- 4.1 任意の実数の平方は非負
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x

-- 4.2 全称命題を特定の元に適用する
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  apply h
  exact ha

-- 4.3 平方が9になる実数を選ぶ
example : ∃ x : ℝ, x ^ 2 = 9 := by
  refine ⟨3, ?_⟩
  norm_num

-- 4.4 存在命題から条件の一部を取り出す
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  rcases h with ⟨x, hxA, hp, hq⟩
  refine ⟨x, ?_⟩
  exact ⟨hxA, hp⟩

-- 4.5 一意存在：2倍すると6になる実数
example : ∃! x : ℝ, 2 * x = 6 := by
  refine ⟨3, ?_, ?_⟩
  norm_num
  intro y hy
  linarith

-- 4.6 制限付き全称量化：正の実数
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  intro x hx
  change 0 < x at hx
  exact le_of_lt hx

-- 4.7 制限付き存在量化：正で平方が4
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  refine ⟨2, ?_, ?_⟩
  change 0 < (2 : ℝ)
  norm_num
  norm_num

-- 4.8 任意の実数より大きい実数が存在する
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 1
  linarith

-- 4.9 すべての実数より大きい実数は存在しない
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y := hy y
  linarith

-- 4.10 全称量化どうしの交換
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  constructor
  intro h y x
  exact h x y
  intro h x y
  exact h y x

-- 4.11 存在量化どうしの交換
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  constructor
  intro h
  rcases h with ⟨x, y, hp⟩
  exact ⟨y, x, hp⟩
  intro h
  rcases h with ⟨y, x, hp⟩
  exact ⟨x, y, hp⟩

-- 4.12 全称量化の否定：反例が存在する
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

-- 4.13 存在量化の否定：どの元も満たさない
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp

-- 4.14 空集合についての全称命題
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  intro x hx
  exfalso
  change False at hx
  exact hx

-- 4.15 空集合についての存在命題
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  intro h
  rcases h with ⟨x, hx, hp⟩
  change False at hx
  exact hx

-- 4.16 多重量化の否定
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  simp only [TextII.notBExists]

-- 4.17 任意の実数には和を0にする相手がある
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  intro x
  refine ⟨-x, ?_⟩
  ring

-- 4.18 否定文を作ることと真偽の判定
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro h
  rcases h with ⟨x, hx⟩
  apply hx (-x)
  ring

-- 4.19 型全体での全称量化の否定
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  have h := TextII.notBForall Set.univ P
  rw [Set.forall_mem_univ] at h
  rw [Set.exists_mem_univ] at h
  exact h

-- 4.20 型全体での存在量化の否定
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  rw [← Set.exists_mem_univ]
  rw [← Set.forall_mem_univ]
  exact TextII.notBExists Set.univ P

-- 4.21 実数の平方の命題を否定する
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  rw [TextII.notAll]
  simp only [not_le]

-- 4.22 正の自然数に最大元があるという主張の否定
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  rw [TextII.notExists]
  simp only [TextII.notAll, not_le]

-- 4.23 発展：正の自然数には最大元がない
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  intro n
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  change n.val + 1 > n.val
  omega

-- 4.24 否定の自動変形：push Not
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  push Not at h
  exact h

-- 4.25 実数列の収束条件を否定する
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

-- 5.1 排中律で示すパースの法則
example (P Q : Prop) : ((P → Q) → P) → P := by
  intro h
  by_cases hp : P
  exact hp
  apply h
  intro hpos
  exfalso
  exact hp hpos

-- 5.2 真理値表を計算する：Bool と decide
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

-- 5.3 含意は一般には恒真式ではない
example : ¬ (∀ P Q : Prop, P → Q) := by
  intro h
  apply h True False
  exact True.intro

-- 5.4 含意と選言：構成的な方向
example (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq

-- 5.5 二重否定の除去と導入
example (P : Prop) : (¬ ¬ P) ↔ P := by
  constructor
  intro h
  by_contra hp
  exact h hp
  intro hp hnp
  exact hnp hp

-- 5.6 連言の否定：構成的な方向
example (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq

-- 5.7 De Morganの法則：選言の否定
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

-- 5.8 同値と双方向の含意：証明項で組み立てる
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  exact ⟨h.mp, h.mpr⟩
  intro h
  exact ⟨h.1, h.2⟩

-- 5.9 前件肯定：後ろ向き推論
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq
  exact hp

-- 5.10 前件肯定：前向き推論
example (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  apply hpq at hp
  exact hp

-- 5.11 前件肯定：have で元の仮定も残す
example (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  have hq : Q := hpq hp
  constructor
  exact hp
  exact hq

-- 5.12 前件肯定を恒真式として表す
example (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  intro h
  rcases h with ⟨hp, hpq⟩
  exact hpq hp

-- 5.13 後件否定：対偶による推論
example (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  intro hp
  apply hnq
  apply hpq
  exact hp

-- 5.14 誤った推論：後件肯定の反例
example : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  intro h
  apply h False True
  intro hf
  exact True.intro
  exact True.intro

-- 5.15 具体的な証人を与える存在証明
example : ∃ x : ℤ, x + 1 = 3 := by
  refine ⟨2, ?_⟩
  norm_num

-- 5.16 場合分けによる存在証明の論理構造
example {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩

-- 5.17 決定可能性が与えられた命題の排中律
example (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp

-- 5.18 真理値表で同値を確認する
example (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  cases p
  cases q
  decide
  decide
  cases q
  decide
  decide

-- 5.19 Prop 上の同値を証明する
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  exact TextII.impAsOr P Q

-- 5.20 前向き推論で二つの含意をつなぐ
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  exact hqr hq

-- 5.21 誤った推論：前件否定の反例
example : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  intro h
  apply h False True
  intro hf
  exact True.intro
  intro hf
  exact hf
  exact True.intro

-- 6.1 列挙した集合への所属
example : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  left
  rfl

-- 6.2 列挙した集合への非所属
example : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  intro h
  rcases h with h1 | h2 | h3
  norm_num at h1
  norm_num at h2
  norm_num at h3

-- 6.3 条件で定めた集合への所属
example : (1 : ℝ) ∈ TextII.squareBelowFour := by
  change (1 : ℝ) ^ 2 < 4
  norm_num

-- 6.4 所属の仮定から条件を取り出す
example (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  change x ^ 2 < 4 at hx
  exact hx

-- 6.5 外延性：要素の順序は関係ない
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

-- 6.6 外延性：重複しても同じ集合
example : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [← or_assoc, or_self]

-- 6.7 部分集合の定義
example {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  constructor
  intro h
  intro x hx
  exact h hx
  intro h
  intro x hx
  exact h x hx

-- 6.8 一点集合の包含と subst
example : ({1} : Set ℤ) ⊆ {1, 2} := by
  intro x hx
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  simp

-- 6.9 部分集合の推移性
example {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hxB : x ∈ B := hAB hx
  apply hBC
  exact hxB

-- 6.10 等号と双方向の包含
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

-- 6.11 双方向の包含から等号を得る
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  exact Set.Subset.antisymm hAB hBA

-- 6.12 平方の条件と開区間の一致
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

-- 6.13 空集合は任意の集合の部分集合
example {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx

-- 6.14 空集合の一意性
example {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  apply (TextII.eqIffSubsetBoth E F).mpr
  constructor
  intro x hx
  exact False.elim (hE x hx)
  intro x hx
  exact False.elim (hF x hx)

-- 6.15 集合を要素とする集合
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  change ({1} : Set ℤ) = {1}
  rfl

-- 6.16 混合集合：数の符号の所属
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl

-- 6.17 混合集合：一点集合の符号の所属
example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  rfl

-- 6.18 混合集合：二重の一点集合は元ではない
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2

-- 6.19 混合集合：二重の一点集合に対応する部分集合
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  rfl

-- 6.20 数の所属
example : TextII.Obj.num 1 ∈ TextII.mixedA := by
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl

-- 6.21 一点集合は元ではない
example : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2

-- 6.22 一点集合は部分集合
example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl

-- 6.23 空集合の包含
example : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  exact TextII.emptySubset TextII.mixedA

-- 6.24 空集合は元ではない
example : TextII.Obj.empty ∉ TextII.mixedA := by
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2

-- 7.1 和集合の定義
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  rfl

-- 7.2 共通部分の定義
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  rfl

-- 7.3 和集合への所属
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  change x ∈ A ∨ x ∈ B
  left
  exact hx

-- 7.4 共通部分への所属
example {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  change x ∈ A ∧ x ∈ B
  exact ⟨ha, hb⟩

-- 7.5 共通部分の所属を分解する
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  change x ∈ A ∧ x ∈ B at hx
  rcases hx with ⟨ha, hb⟩
  exact ha

-- 7.6 共通部分は元の集合の部分集合
example {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hb⟩
  exact ha

-- 7.7 元の集合は和集合の部分集合
example {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx

-- 7.8 差集合の定義
example {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  rfl

-- 7.9 差集合は元の集合の部分集合
example {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hnb⟩
  exact ha

-- 7.10 型全体に対する補集合
example {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  rfl

-- 7.11 全体型と相対補集合
example {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  ext x
  change (True ∧ x ∉ A) ↔ x ∉ A
  constructor
  intro h
  exact h.2
  intro h
  exact ⟨True.intro, h⟩

-- 7.12 相対補集合のDe Morgan：和集合の否定
example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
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
  apply hna
  exact ha
  apply hnb
  exact hb

-- 7.13 相対補集合のDe Morgan：共通部分の否定
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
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

-- 7.14 論理版De Morganを補集合に応用する
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  constructor
  ext x
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  ext x
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)

-- 7.15 分配法則：共通部分が外側
example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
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

-- 7.16 分配法則：和集合が外側
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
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

-- 7.17 対称差：どちらか一方だけに属する
example {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rfl

-- 7.18 対称差が空集合であるための必要十分条件
example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  constructor
  intro h
  ext x
  constructor
  intro ha
  by_contra hnb
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  rw [h] at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  exact hx
  intro h
  subst B
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hna⟩ | hright
  exact hna ha
  rcases hright with ⟨hb, hnb⟩
  exact hnb hb
  intro hf
  exact False.elim hf

-- 7.19 二度に分けて差集合を取る
example {α : Type*} (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  constructor
  intro h
  rcases h with ⟨⟨ha, hnb⟩, hnc⟩
  exact ⟨ha, hnb, hnc⟩
  intro h
  rcases h with ⟨ha, hnb, hnc⟩
  exact ⟨⟨ha, hnb⟩, hnc⟩

-- 7.20 二つの De Morgan の法則をつなぐ
example {α : Type*} (U A B C : Set α) : U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  rw [TextII.relativeDeMorganInter U A (B ∪ C)]
  rw [TextII.relativeDeMorganUnion U B C]

-- 8.1 集合族：実数を添字とする一点集合
example : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  exact Set.mem_singleton_iff.mpr rfl

-- 8.2 添字付き和集合の所属条件
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  exact Set.mem_iUnion

-- 8.3 添字付き共通部分の所属条件
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  exact Set.mem_iInter

-- 8.4 和集合への所属：添字を選ぶ
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  rw [Set.mem_iUnion]
  exact ⟨j, hj⟩

-- 8.5 和集合の所属から添字を取り出す
example {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨j, hj⟩
  exact ⟨j, hj⟩

-- 8.6 共通部分への所属：任意の添字
example {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  rw [Set.mem_iInter]
  intro i
  exact h i

-- 8.7 共通部分の所属を特定の添字に適用する
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  rw [Set.mem_iInter] at hx
  exact hx j

-- 8.8 各集合は和集合に含まれる
example {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  intro x hx
  rw [Set.mem_iUnion]
  exact ⟨j, hx⟩

-- 8.9 共通部分は各集合に含まれる
example {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  intro x hx
  rw [Set.mem_iInter] at hx
  exact hx j

-- 8.10 空の添字型：和集合は空集合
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

-- 8.11 空の添字型：共通部分は全体集合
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

-- 8.12 全体集合 U を明示した空の和集合
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  ext x
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨hu, i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf

-- 8.13 全体集合 U を明示した空の共通部分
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

-- 8.14 Archimedes性：実数より大きい自然数
example (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  exact exists_nat_gt x

-- 8.15 正の自然数に関するArchimedes性
example (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith

-- 8.16 正の添字を実数として扱う
example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property

-- 8.17 半径 1/n は正である
example (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn

-- 8.18 任意の正の実数より小さい 1/n を選ぶ
example (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul

-- 8.19 原点を中心とする開区間の共通部分
example : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  rw [TextII.centeredOpen, Set.mem_Ioo] at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  rw [TextII.centeredOpen, Set.mem_Ioo]
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp

-- 8.20 正の開区間の共通部分は空
example : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  intro hall
  have h1 := hall ⟨1, Nat.zero_lt_succ 0⟩
  rw [TextII.positiveOpen, Set.mem_Ioo] at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf

-- 8.21 無限個のDe Morgan：和集合の補集合
example {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iUnion, Set.mem_iInter]
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi

-- 8.22 無限個のDe Morgan：共通部分の補集合
example {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iInter, Set.mem_iUnion]
  rw [TextII.notAll]
  rfl

-- 8.23 全体集合 U に関する De Morgan：和集合を除く場合
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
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

-- 8.24 全体集合 U に関する De Morgan：共通部分を除く場合
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  by_contra hne
  apply hn
  refine ⟨hu, ?_⟩
  intro i
  by_contra hi
  exact hne ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)

-- 8.25 閉区間の和集合は実数全体
example : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  ext x
  rw [Set.mem_iUnion]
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

-- 8.26 半無限区間の共通部分は空
example : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  have hx := hall n
  change (n.val : ℝ) ≤ x at hx
  linarith
  intro hf
  exact False.elim hf

-- 8.27 補充演習：共通部分の定理とDe Morganを再利用する
example : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  rw [← TextII.complIInter TextII.centeredOpen]
  rw [TextII.centeredOpenInter]

-- 9.1 冪集合の定義
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

-- 9.2 空集合は冪集合の元
example {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  exact Set.empty_subset A

-- 9.3 集合自身は冪集合の元
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  intro x hx
  exact hx

-- 9.4 一点集合が冪集合に属する条件
example {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  constructor
  intro h
  apply h
  exact Set.mem_singleton_iff.mpr rfl
  intro ha
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

-- 9.5 空集合の冪集合は一点集合
example {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  ext B
  constructor
  intro hB
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  intro hB
  subst B
  exact Set.empty_subset (∅ : Set α)

-- 9.6 冪集合の包含
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  intro S hS
  intro x hx
  have hxA : x ∈ A := hS hx
  exact hAB hxA

-- 9.7 有限集合では重複を数えない
example {α : Type*} [DecidableEq α] (A : Finset α) (a : α) (ha : a ∈ A) : (insert a A).card = A.card := by
  have he : insert a A = A := Finset.insert_eq_of_mem ha
  rw [he]

-- 9.8 一点集合は有限集合の冪集合に属するか
example (n : ℕ) (hn : n ∈ TextII.two) : ({n} : Finset ℕ) ∈ TextII.two.powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst x
  exact hn

-- 9.9 冪集合から元の候補を取り出す
example (S : Finset ℕ) (hS : S ∈ TextII.two.powerset) (x : ℕ) (hx : x ∈ S) : x = 1 ∨ x = 2 := by
  rw [Finset.mem_powerset] at hS
  have ht : x ∈ TextII.two := hS hx
  unfold TextII.two at ht
  rw [Finset.mem_insert, Finset.mem_singleton] at ht
  exact ht

-- 9.10 冪集合の要素数
example {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A

-- 9.11 順序対の二つの成分
example : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  constructor
  rfl
  rfl

-- 9.12 順序対の等号と成分の等号
example {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg Prod.fst h
  exact congrArg Prod.snd h
  intro h
  rcases h with ⟨hac, hbd⟩
  apply Prod.ext
  exact hac
  exact hbd

-- 9.13 順序対は順番を区別する
example : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  intro h
  have hbad : (1 : ℕ) = 2 := congrArg Prod.fst h
  norm_num at hbad

-- 9.14 補足：Kuratowski の構成と第一成分
example {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  unfold TextII.kuratowski at hS
  rcases hS with h1 | h2
  subst S
  exact Set.mem_singleton_iff.mpr rfl
  subst S
  left
  rfl

-- 9.15 直積の定義
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  rfl

-- 9.16 直積への所属を証明する
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  constructor
  exact ha
  exact hb

-- 9.17 直積から第一成分の所属を取り出す
example {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  exact hp.1

-- 9.18 直積と存在量化
example {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  constructor
  intro hz
  rcases z with ⟨a, b⟩
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  intro h
  rcases h with ⟨a, ha, b, hb, heq⟩
  subst z
  exact ⟨ha, hb⟩

-- 9.19 直積は一般に交換できない
example : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  intro h
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨rfl, rfl⟩
  rw [h] at hp
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  norm_num at hbad

-- 9.20 有限集合の直積の要素数
example {α β : Type*} (A : Finset α) (B : Finset β) : (A ×ˢ B).card = A.card * B.card := by
  exact Finset.card_product A B

-- 9.21 三元集合の冪集合に二元集合が属する
example : ({TextII.Letter.a, TextII.Letter.c} : Finset TextII.Letter) ∈ TextII.letters.powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ha | hc
  subst x
  unfold TextII.letters
  rw [Finset.mem_insert]
  left
  rfl
  subst x
  unfold TextII.letters
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  right
  right
  rfl

-- 9.22 三元の有限集合に冪集合の公式を適用する
example {α : Type*} (A : Finset α) (hA : A.card = 3) : A.powerset.card = 8 := by
  rw [TextII.powersetCard]
  rw [hA]
  norm_num

-- 9.23 発展：相異なる三元の冪集合の要素数
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  norm_num [TextII.powersetCard, hcard]

-- 9.24 有限集合の直積への所属
example : (2, 5) ∈ TextII.exerciseA ×ˢ TextII.exerciseB := by
  rw [Finset.mem_product]
  constructor
  unfold TextII.exerciseA
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  right
  left
  rfl
  unfold TextII.exerciseB
  rw [Finset.mem_insert, Finset.mem_singleton]
  right
  rfl

-- 9.25 直積の順序を入れ替える
example (a b : ℕ) (hab : (a, b) ∈ TextII.exerciseA ×ˢ TextII.exerciseB) : (b, a) ∈ TextII.exerciseB ×ˢ TextII.exerciseA := by
  rw [Finset.mem_product] at hab
  rw [Finset.mem_product]
  exact ⟨hab.2, hab.1⟩

-- 9.26 直積の公式を要素数の仮定に適用する
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A ×ˢ B).card = 6 := by
  rw [Finset.card_product]
  rw [hA, hB]

-- 9.27 部分集合にならない有限集合
example (S : Finset ℕ) (h : 6 ∈ S) : S ∉ TextII.exerciseB.powerset := by
  intro hS
  rw [Finset.mem_powerset] at hS
  have h6 : 6 ∈ TextII.exerciseB := hS h
  unfold TextII.exerciseB at h6
  rw [Finset.mem_insert, Finset.mem_singleton] at h6
  rcases h6 with h4 | h5
  norm_num at h4
  norm_num at h5

-- 9.28 冪集合と直積の公式を組み合わせる
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A.powerset ×ˢ B.powerset).card = 32 := by
  rw [Finset.card_product]
  rw [TextII.powersetCard, TextII.powersetCard]
  rw [hA, hB]
  norm_num

-- 9.29 空集合との直積
example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  ext p
  constructor
  intro h
  exact h.2
  intro hf
  exact False.elim hf

-- 10.1 順序対の集合：大小関係の成立
example : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  norm_num

-- 10.2 順序を逆にすると関係は成立しない
example : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  change ¬ ((2 : ℕ) < 1)
  norm_num

-- 10.3 有限集合上の関係は直積の部分集合
example : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

-- 10.4 命題関数としての二項関係
example : TextII.lessRel 2 5 := by
  unfold TextII.lessRel
  norm_num

-- 10.5 命題関数から順序対の集合へ
example {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  rfl

-- 10.6 順序対の集合から命題関数へ
example {α β : Type*} (S : Set (α × β)) (a : α) (b : β) : TextII.relationOfSet S a b ↔ (a, b) ∈ S := by
  rfl

-- 10.7 等号の反射性
example {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  unfold TextII.RelRefl
  intro a
  rfl

-- 10.8 部分集合上の反射性
example {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  unfold TextII.RelReflOn
  intro a ha
  unfold TextII.RelRefl at h
  exact h a

-- 10.9 等号の対称性
example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  unfold TextII.RelSymm
  intro a b hab
  rw [hab]

-- 10.10 等号の反対称性
example {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact hab

-- 10.11 等号の推移性
example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rw [hab]
  exact hbc

-- 10.12 自然数の順序：反射性
example : TextII.RelRefl TextII.leRel := by
  unfold TextII.RelRefl
  intro a
  exact le_refl a

-- 10.13 自然数の順序：対称性の反例
example : ¬ TextII.RelSymm TextII.leRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  change (2 : ℕ) ≤ 1 at h21
  norm_num at h21

-- 10.14 自然数の順序：反対称性
example : TextII.RelAntisymm TextII.leRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  exact le_antisymm hab hba

-- 10.15 自然数の順序：推移性
example : TextII.RelTrans TextII.leRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  exact le_trans hab hbc

-- 10.16 整数の整除関係：成立
example : TextII.dvdRel 2 6 := by
  unfold TextII.dvdRel
  refine ⟨3, ?_⟩
  norm_num

-- 10.17 整数の整除関係：不成立
example : ¬ TextII.dvdRel 6 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- 10.18 整数の整除関係：反射性
example : TextII.RelRefl TextII.dvdRel := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.dvdRel
  refine ⟨1, ?_⟩
  ring

-- 10.19 整数の整除関係：推移性
example : TextII.RelTrans TextII.dvdRel := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.dvdRel
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

-- 10.20 整数の整除関係：対称性の反例
example : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  unfold TextII.RelSymm at h
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  rcases h21 with ⟨k, hk⟩
  omega

-- 10.21 整数の整除関係：反対称性の反例
example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  unfold TextII.RelAntisymm at h
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  norm_num at hbad

-- 10.22 差が偶数となる関係：成立
example : TextII.evenDiff 1 3 := by
  unfold TextII.evenDiff
  refine ⟨-1, ?_⟩
  norm_num

-- 10.23 差が偶数となる関係：反射性
example : TextII.RelRefl TextII.evenDiff := by
  unfold TextII.RelRefl
  intro a
  unfold TextII.evenDiff
  refine ⟨0, ?_⟩
  ring

-- 10.24 差が偶数となる関係：対称性
example : TextII.RelSymm TextII.evenDiff := by
  unfold TextII.RelSymm
  intro a b hab
  rcases hab with ⟨k, hk⟩
  unfold TextII.evenDiff
  refine ⟨-k, ?_⟩
  omega

-- 10.25 差が偶数となる関係：反対称性の反例
example : ¬ TextII.RelAntisymm TextII.evenDiff := by
  intro h
  unfold TextII.RelAntisymm at h
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  norm_num at hbad

-- 10.26 差が偶数となる関係：推移性
example : TextII.RelTrans TextII.evenDiff := by
  unfold TextII.RelTrans
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  unfold TextII.evenDiff
  refine ⟨k + l, ?_⟩
  omega

-- 10.27 補充演習：厳密な大小関係は反射的でない
example : ¬ TextII.RelRefl TextII.lessRel := by
  intro h
  unfold TextII.RelRefl at h
  have h0 : TextII.lessRel 0 0 := h 0
  change (0 : ℤ) < 0 at h0
  norm_num at h0

-- 10.28 補充演習：厳密な大小関係の反対称性
example : TextII.RelAntisymm TextII.lessRel := by
  unfold TextII.RelAntisymm
  intro a b hab hba
  change a < b at hab
  change b < a at hba
  omega

-- 10.29 総仕上げ：三つの性質を組み合わせる
example : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  constructor
  exact TextII.evenDiffSymm
  exact TextII.evenDiffTrans

-- 11.1 三つの性質から同値関係へ
example : Equivalence TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc

-- 11.2 3を法とする合同：成立
example : TextII.modRel 3 1 4 := by
  unfold TextII.modRel
  refine ⟨-1, ?_⟩
  norm_num

-- 11.3 3を法とする合同：不成立
example : ¬ TextII.modRel 3 1 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

-- 11.4 任意の法についての反射性
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring

-- 11.5 任意の法についての対称性
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]

-- 11.6 任意の法についての推移性
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]

-- 11.7 合同関係は同値関係
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

-- 11.8 同値類への所属の定義
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  rfl

-- 11.9 代表元自身は同値類に属する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  simp only [TextII.mem_eqClass]
  exact h.refl a

-- 11.10 共通の元を持つ同値類は一致
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  simp only [TextII.mem_eqClass] at hxa
  simp only [TextII.mem_eqClass] at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  apply Set.ext
  intro y
  simp only [TextII.mem_eqClass]
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)

-- 11.11 同値性と同値類の等号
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

-- 11.12 合同な整数の同値類は等しい
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  refine ⟨1, ?_⟩
  norm_num

-- 11.13 分割の準備：各同値類は空でない
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩

-- 11.14 分割の準備：交わるブロックは一致する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩

-- 11.15 分割の準備：同値類で全体を覆う
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x

-- 11.16 同値関係から分割を作る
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

-- 11.17 分割から作る関係：反射性
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩

-- 11.18 分割から作る関係：対称性
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩

-- 11.19 分割から作る関係：推移性
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩

-- 11.20 分割から同値関係を作る
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc

-- 11.21 同値関係を一往復して復元する
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  simp only [TextII.mem_eqClass] at ha
  simp only [TextII.mem_eqClass] at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩

-- 11.22 分割の復元の準備：ブロックと同値類の一致
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  apply Set.ext
  intro x
  simp only [TextII.mem_eqClass]
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩

-- 11.23 分割を一往復して復元する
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

-- 11.24 商型：同値な代表元は等しい
example : TextII.q3 1 = TextII.q3 4 := by
  unfold TextII.q3
  apply Quotient.sound
  change TextII.modRel 3 1 4
  refine ⟨-1, ?_⟩
  norm_num

-- 11.25 商型：同値でない代表元は異なる
example : TextII.q3 1 ≠ TextII.q3 2 := by
  intro h
  unfold TextII.q3 at h
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  rcases hr with ⟨k, hk⟩
  omega

-- 11.26 法4の同値類の具体的な形
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  apply Set.ext
  intro x
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

-- 11.27 整数は剰余と合同
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega

-- 11.28 剰余は四通り
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

-- 11.29 同値類は四つの候補に限られる
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have hmod := TextII.mod4Remainder n
  have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp hmod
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

-- 11.30 四つの同値類は互いに異なる
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega

-- 11.31 商集合を列挙する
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

-- 11.32 二つのブロックへの所属条件
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  rw [TextII.mem_blocks] at hS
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
  rw [TextII.mem_blocks]
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  right
  rfl

-- 11.33 分割が定める関係を列挙する
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro p
  rcases p with ⟨a, b⟩
  rw [Set.mem_ofPred_eq]
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [TextII.pairEqIff]
  omega

-- 12.1 包含関係は半順序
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

-- 12.2 正の自然数の整除：反射性
example : TextII.RelRefl TextII.dvdOrder := by
  intro a
  refine ⟨1, ?_⟩
  ring

-- 12.3 正の自然数の整除：反対称性
example : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2

-- 12.4 正の自然数の整除：推移性
example : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring

-- 12.5 正の自然数の整除は半順序
example : TextII.IsPartialRel TextII.dvdOrder := by
  constructor
  exact TextII.dvdOrderRefl
  constructor
  exact TextII.dvdOrderAnti
  exact TextII.dvdOrderTrans

-- 12.6 実数の比較可能性
example : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  intro a b
  exact le_total a b

-- 12.7 最大元の一意性
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  have hmn : R m n := hn.2 m hm.1
  have hnm : R n m := hm.2 n hn.1
  exact hR.2.1 m n hmn hnm

-- 12.8 最小元の一意性
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  have hmn : R m n := hm.2 n hn.1
  have hnm : R n m := hn.2 m hm.1
  exact hR.2.1 m n hmn hnm

-- 12.9 最大元なら極大元
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hmb, hne⟩
  have hbm : R b m := hm.2 b hb
  exact hne (hR.2.1 m b hmb hbm)

-- 12.10 最小元なら極小元
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hbm, hne⟩
  have hmb : R m b := hm.2 b hb
  exact hne (hR.2.1 b m hbm hmb)

-- 12.11 全順序では極大元が最大元になる
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  classical
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  rw [← heq]
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩

-- 12.12 一点を除いた集合は真部分集合
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)

-- 12.13 一点を除いた真部分集合は極大
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  classical
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  rw [hyEq]
  exact hx
  apply hsub
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

-- 12.14 1,2 からなる極大元
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

-- 12.15 1,3 からなる極大元
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {2}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

-- 12.16 2,3 からなる極大元
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

-- 12.17 台集合を制限すると上界が存在しない
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  classical
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  rw [hxa]
  apply hbT
  exact ⟨hxa ▸ hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  apply haT
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩

-- 12.18 真部分集合全体に最大元はない
example {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  intro h
  rcases h with ⟨m, hm⟩
  apply TextII.noUpperOmissions X a b hne
  refine ⟨m, hm.1, ?_, ?_⟩
  exact hm.2 _ (TextII.omitProper X a ha)
  exact hm.2 _ (TextII.omitProper X b hb)

-- 12.19 上限の一意性
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  have hst : R s t := hs.2 t ht.1
  have hts : R t s := ht.2 s hs.1
  exact hR.2.1 s t hst hts

-- 12.20 下限の一意性
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  have hst : R s t := ht.2 s hs.1
  have hts : R t s := hs.2 t ht.1
  exact hR.2.1 s t hst hts

-- 12.21 最大元なら上限
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  constructor
  exact hm.2
  intro u hu
  exact hu m hm.1

-- 12.22 集合に属する上限なら最大元
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  exact ⟨hmem, hs.1⟩

-- 12.23 最小元なら下限
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  constructor
  exact hm.2
  intro l hl
  exact hl m hm.1

-- 12.24 集合に属する下限なら最小元
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  exact ⟨hmem, hs.1⟩

-- 12.25 一点集合二つの上界の条件
example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  constructor
  intro h
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  constructor
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  intro h S hS x hx
  rcases hS with heq | heq
  subst S
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.1
  subst S
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.2

-- 12.26 一点集合二つの上限
example : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  constructor
  apply (TextII.singletonUpperIff _).mpr
  constructor
  simp
  simp
  intro U hU x hx
  have h := (TextII.singletonUpperIff U).mp hU
  rcases hx with heq | heq
  subst x
  exact h.1
  subst x
  exact h.2

-- 12.27 確認問題：下界は空集合だけ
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

-- 12.28 確認問題：下限は空集合
example : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  constructor
  exact (TextII.singletonLowerIff ∅).mpr rfl
  intro L hL
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  subst L
  exact Set.empty_subset ∅

-- 12.29 開区間：上界候補より大きい点を作る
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

-- 12.30 開区間 (0,1) の上限は1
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

-- 12.31 開区間の反転
example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  constructor
  linarith
  linarith

-- 12.32 開区間 (0,1) の下限は0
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

-- 12.33 冪集合の最大元
example {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  constructor
  intro x hx
  exact hx
  intro S hS
  exact hS

-- 12.34 冪集合の最小元
example {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  constructor
  exact Set.empty_subset X
  intro S hS
  exact Set.empty_subset S

-- 12.35 一点集合の包含の補助定理
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

-- 12.36 冪集合は全順序でない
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

-- 12.37 最小公倍数12の整除条件
example (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  have h : Nat.lcm 4 6 = 12 := rfl
  rw [← h]
  exact Nat.lcm_dvd_iff

-- 12.38 上界は12の正の倍数
example (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  constructor
  intro h
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  apply (TextII.dvd12Iff u.val).mpr
  exact ⟨h4, h6⟩
  intro h b hb
  have hd := (TextII.dvd12Iff u.val).mp h
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2

-- 12.39 整除順序での上限は12
example : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu

-- 12.40 12は集合に属さない
example : TextII.p12 ∉ TextII.B46 := by
  intro h
  unfold TextII.B46 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn

-- 12.41 最大元は存在しない
example : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  intro h
  rcases h with ⟨m, hm⟩
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  subst m
  exact TextII.p12NotMem hm.1

-- 13.1 平方写像の値
example : TextII.squareMap 3 = 9 := by
  unfold TextII.squareMap
  norm_num

-- 13.2 異なる入力でも同じ値
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  unfold TextII.squareMap
  ring

-- 13.3 写像のグラフの所属条件
example {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  rfl

-- 13.4 グラフでは出力がただ一つ存在する
example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  refine ⟨f a, ?_, ?_⟩
  rfl
  intro b hb
  exact hb.symm

-- 13.5 有限型の要素数
example : Fintype.card (Fin 3) = 3 := by
  simp only [Fintype.card_fin]

-- 13.6 有限型間の写像の個数
example (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]

-- 13.7 二元集合間の写像は四つ
example : Fintype.card (Fin 2 → Fin 2) = 4 := by
  exact TextII.finiteMapCard 2 2

-- 13.8 無限列を写像として表す
example (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  unfold TextII.alternating
  simp [h]

-- 13.9 有限列を写像として表す
example : TextII.triple 1 = 11 := by
  unfold TextII.triple
  decide

-- 13.10 写像の外延性を使う
example {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

-- 13.11 空の定義域からの写像は一つ
example {β : Type*} : ∃! f : Fin 0 → β, True := by
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  intro g hg
  funext i
  exact Fin.elim0 i

-- 13.12 像への所属を存在量化で読む
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  rfl

-- 13.13 平方写像の像は非負の実数全体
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

-- 13.14 終域を非負実数に変更する
example (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  rfl

-- 13.15 式が異なっても等しい写像
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  funext x
  exact (Real.sqrt_sq_eq_abs x).symm

-- 13.16 写像の等号から値の等号へ
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrArg (fun k : α → β => k x) h

-- 13.17 恒等写像
example {α : Type*} (x : α) : id x = x := by
  rfl

-- 13.18 部分型による写像の制限
example {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  rfl

-- 13.19 部分集合の像の所属条件
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  rfl

-- 13.20 制限した写像の像と部分集合の像
example {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  apply Set.ext
  intro y
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩

-- 13.21 写像の合成の定義
example {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  rfl

-- 13.22 足してから二乗する
example (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  rfl

-- 13.23 二乗してから足す
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  rfl

-- 13.24 合成は一般に可換でない
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  intro h
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at hval
  norm_num at hval

-- 13.25 合成の結合律
example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  rfl

-- 13.26 恒等写像との合成：左
example {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl

-- 13.27 恒等写像との合成：右
example {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl

-- 13.28 元の写像の像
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

-- 13.29 制限した写像の像
example : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring

-- 13.30 異なる入力が同じ値を取る
example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨1, -1, ?_, ?_⟩
  norm_num
  unfold TextII.shiftedSquare
  norm_num

-- 13.31 制限後は値の一致から入力の一致
example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  have hroot := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  apply Subtype.ext
  exact hroot

-- 13.32 二倍してから足す
example : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  funext x
  rfl

-- 13.33 足してから二倍する
example : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  funext x
  change 2 * (x + 1) = 2 * x + 2
  ring

-- 13.34 二つの合成写像は異なる
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  norm_num at hv

-- 14.1 単射の定義を読む
example {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  intro a b hab
  exact h a b hab

-- 14.2 一次写像は単射
example : Function.Injective TextII.affine := by
  intro a b hab
  change 2 * a + 1 = 2 * b + 1 at hab
  linarith

-- 14.3 全射の定義を読む
example {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  intro y
  exact h y

-- 14.4 一次写像は全射
example : Function.Surjective TextII.affine := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  change 2 * ((y - 1) / 2) + 1 = y
  ring

-- 14.5 全射と像が終域に一致すること
example {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  constructor
  intro hf
  apply Set.ext
  intro y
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

-- 14.6 平方写像の二つの値
example : TextII.squareMap 1 = TextII.squareMap (-1) := by
  unfold TextII.squareMap
  norm_num

-- 14.7 平方写像は単射でない
example : ¬ Function.Injective TextII.squareMap := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  norm_num at hbad

-- 14.8 平方写像は全射でない
example : ¬ Function.Surjective TextII.squareMap := by
  intro hf
  rcases hf (-1) with ⟨x, hx⟩
  change x ^ 2 = -1 at hx
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

-- 14.9 一次写像は全単射
example : Function.Bijective TextII.affine := by
  constructor
  exact TextII.affineInjective
  exact TextII.affineSurjective

-- 14.10 全単射と入力の一意存在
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

-- 14.11 一次写像の逆：左から合成
example : TextII.affineInv ∘ TextII.affine = id := by
  funext x
  change (2 * x + 1 - 1) / 2 = x
  ring

-- 14.12 一次写像の逆：右から合成
example : TextII.affine ∘ TextII.affineInv = id := by
  funext y
  change 2 * ((y - 1) / 2) + 1 = y
  ring

-- 14.13 存在証明から証人を選ぶ
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  exact Classical.choose_spec h

-- 14.14 全射から構成した写像は右逆写像
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)

-- 14.15 単射性を使って左逆写像を得る
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)

-- 14.16 左逆写像があれば単射
example {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  have heq : g (f a) = g (f b) := congrArg g hab
  rw [hl a, hl b] at heq
  exact heq

-- 14.17 右逆写像があれば全射
example {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  exact hr y

-- 14.18 合成の等号から左逆写像の条件へ
example {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  intro x
  exact congrArg (fun k : α → α => k x) hl

-- 14.19 合成の等号から右逆写像の条件へ
example {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrArg (fun k : β → β => k y) hr

-- 14.20 全単射と逆写像の存在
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

-- 14.21 逆写像の一意性
example {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  funext y
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  have heq : g (f (h y)) = h y := hl (h y)
  rw [hr y] at heq
  exact heq

-- 14.22 片側逆写像の反例：左の合成
example : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  funext x
  cases x
  rfl

-- 14.23 片側逆写像の反例：右の合成は異なる
example : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  intro h
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  cases hbad

-- 14.24 整数の二倍は単射
example : Function.Injective TextII.doubleInt := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega

-- 14.25 整数の二倍は全射でない
example : ¬ Function.Surjective TextII.doubleInt := by
  intro hf
  rcases hf 1 with ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega

-- 14.26 非負実数を終域とする平方写像の値
example : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  apply Subtype.ext
  exact TextII.squareEqualValues

-- 14.27 終域を変えても非単射
example : ¬ Function.Injective TextII.squareToNonneg := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  norm_num at hbad

-- 14.28 終域を変えると全射
example : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property

-- 14.29 補充：非負実数上の平方は単射
example : Function.Injective TextII.squareOnNonneg := by
  intro a b hab
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  have hr := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  apply Subtype.ext
  exact hr

-- 14.30 補充：非負実数上の平方は全射
example : Function.Surjective TextII.squareOnNonneg := by
  intro y
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property

-- 14.31 補充：非負実数上の平方は全単射
example : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective

-- 14.32 総仕上げ：平方写像の逆写像の存在
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  exact TextII.squareOnNonnegBijective

open Set

-- 15.1 像の所属条件
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  rfl

-- 15.2 像への所属を証明する
example {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl

-- 15.3 逆像の所属条件
example {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  rfl

-- 15.4 逆像への所属を証明する
example {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  exact hx

-- 15.5 逆写像による像と逆像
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

-- 15.6 準備：非負の二数の積
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb

-- 15.7 準備：平方の上界から下側の境界
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]

-- 15.8 準備：平方の上界から上側の境界
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  by_contra hn
  have hlt : r < x := lt_of_not_ge hn
  have h1 : 0 < x - r := by linarith
  have h2 : 0 < x + r := by linarith
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  nlinarith only [h, hp]

-- 15.9 平方の上界と区間の同値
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

-- 15.10 平方の下界と二つの範囲の同値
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

-- 15.11 準備：半径2の上界
example (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have h := TextII.sqLeBound x 2 (by norm_num)
  norm_num at h
  exact h

-- 15.12 準備：半径1の下界
example (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  have h := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at h
  exact h

-- 15.13 区間の像：負の平方根を選ぶ一般形
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  apply Set.ext
  intro y
  simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]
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

-- 15.14 区間 [-2,1] の像
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- 15.15 区間 [1,4] の逆像
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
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

-- 15.16 負の区間の逆像は空集合
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  apply Set.ext
  intro x
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  constructor
  intro h
  linarith [h.2, sq_nonneg x]
  intro h
  exact False.elim h

-- 15.17 一点集合の逆像は二点になる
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

-- 15.18 和集合の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl

-- 15.19 共通部分の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl

-- 15.20 補集合の逆像
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  apply Set.ext
  intro x
  rfl

-- 15.21 補足：差集合の逆像
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl

-- 15.22 像と和集合
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  apply Set.ext
  intro y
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

-- 15.23 像と共通部分：常に成立する包含
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  constructor
  exact ⟨x, hx.1, heq⟩
  exact ⟨x, hx.2, heq⟩

-- 15.24 単射なら共通部分の像で等号
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have heq : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf heq
  rw [← hst] at ht
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

-- 15.25 反例の準備：-1 の像に 1 が属する
example : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  refine ⟨-1, ?_, ?_⟩
  rfl
  change (-1 : ℝ) ^ 2 = 1
  norm_num

-- 15.26 反例の準備：1 の像に 1 が属する
example : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  refine ⟨1, ?_, ?_⟩
  rfl
  change (1 : ℝ) ^ 2 = 1
  norm_num

-- 15.27 共通部分の像の反例
example : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  intro h
  have hy := And.intro TextII.squareImageMinusOne TextII.squareImageOne
  rw [← Set.mem_inter_iff] at hy
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith

-- 15.28 像の逆像への包含
example {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  exact TextII.imageIntro f S x hx

-- 15.29 等号が成立しない例
example : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  intro h
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  rw [h] at hx
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  norm_num at hbad

-- 15.30 単射なら像の逆像は元の集合
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  apply Set.Subset.antisymm
  intro x hx
  rcases hx with ⟨s, hs, heq⟩
  have he : s = x := hf heq
  rw [← he]
  exact hs
  exact TextII.subsetPreimageImage f S

-- 15.31 すべての像の逆像の等号から単射性
example {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  intro a b hab
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  rw [h {a}] at hb
  exact (Set.mem_singleton_iff.mp hb).symm

-- 15.32 逆像の像からの包含
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  change f x ∈ T at hx
  rw [heq] at hx
  exact hx

-- 15.33 区間 [-1,1] の逆像
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]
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

-- 15.34 区間 [-1,1] の像
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- 15.35 逆像の像の反例
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  intro h
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← h] at hx
  linarith only [hx.1]

-- 15.36 全射なら逆像の像は元の集合
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.imagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, heq⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy

-- 15.37 補足：逆像の像は値域との共通部分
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

-- 15.38 総仕上げ：全単射なら二つの操作で元に戻る
example {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  constructor
  exact TextII.preimageImageOfInjective f hf.1 S
  exact TextII.imagePreimageOfSurjective f hf.2 T

-- 16.1 合成写像の値の復習
example {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  rfl

-- 16.2 単射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid

-- 16.3 全射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change g (f a) = c
  rw [ha]
  exact hb

-- 16.4 全単射同士の合成
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2

-- 16.5 合成が単射なら最初が単射
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp

-- 16.6 合成が全射なら最後が全射
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha

-- 16.7 合成が全単射の場合
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2

-- 16.8 中間集合の反例：合成は全単射
example : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  constructor
  intro a b hab
  cases a
  cases b
  rfl
  intro c
  cases c
  exact ⟨(), rfl⟩

-- 16.9 中間集合の反例：最初は非全射
example : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  cases ha

-- 16.10 中間集合の反例：最後は非単射
example : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad

-- 16.11 自然な射影
example {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  rfl

-- 16.12 商写像は常に全射
example {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩

-- 16.13 Quotient.lift の計算規則
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  rfl

-- 16.14 商型からの写像：代表元での値
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

-- 16.15 商集合を通る写像の存在
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl

-- 16.16 商集合を通る写像の一意性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  exact hv.symm

-- 16.17 写像の一意存在
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH

-- 16.18 商集合を通る写像の全射性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf

-- 16.19 合同類への商写像
example (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  rfl

-- 16.20 法4の合同なら法2の合同
example (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring

-- 16.21 法2の商型の等号
example (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  exact TextII.mod4To2Rel a b h

-- 16.22 法4から法2への写像
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  rfl

-- 16.23 法4から法2への写像は全射
example : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)

-- 16.24 反例の準備：法4で0と4は同値
example : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  refine ⟨-1, ?_⟩
  norm_num

-- 16.25 反例の準備：法3で0と4は異なる
example : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega

-- 16.26 指定された法4から法3への写像は存在しない
example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq

-- 16.27 商写像の単射性の特徴付け
example {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  constructor
  intro hi a b hab
  apply hi
  exact Quotient.sound hab
  intro h a b hab
  apply h a b
  exact Quotient.exact hab

-- 16.28 補充：同じ値を取る入力の同値関係
example {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  rfl

-- 16.29 補充：終域を像に変更する
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  rfl

-- 16.30 補充：像への写像は代表元によらない
example {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h

-- 16.31 補充：商型から像への写像の値
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  rfl

-- 16.32 補充：商型から像への写像は単射
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  exact Quotient.sound heq

-- 16.33 補充：商型から像への写像は全射
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha

-- 16.34 総仕上げ：商集合と像の間の全単射
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f

-- 17.1 Fin n の元に含まれる範囲の証明
example (n : ℕ) (i : Fin n) : i.val < n := by
  exact i.isLt

-- 17.2 Fin 0 に元は存在しない
example : ¬ Nonempty (Fin 0) := by
  intro h
  rcases h with ⟨i⟩
  have hi : i.val < 0 := i.isLt
  omega

-- 17.3 Fin n は有限型
example (n : ℕ) : Finite (Fin n) := by
  infer_instance

-- 17.4 Fin n の要素数
example (n : ℕ) : Fintype.card (Fin n) = n := by
  simp only [Fintype.card_fin]

-- 17.5 有限性から番号付けを得る
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  exact ⟨Fintype.equivFin α⟩

-- 17.6 対応する元を除く：順方向の値
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  intro h
  exact x.property (e.injective h)

-- 17.7 対応する元を除く：逆方向の値
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  intro h
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  rw [e.apply_symm_apply] at heq
  exact y.property heq

-- 17.8 対応する元を除く：全単射の構成
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  rfl

-- 17.9 対応する元を除く：左逆写像
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  apply Subtype.ext
  exact e.symm_apply_apply x.val

-- 17.10 対応する元を除く：右逆写像
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  apply Subtype.ext
  exact e.apply_symm_apply y.val

-- 17.11 番号を一つ除いて詰め直す
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  exact ⟨finSuccAboveEquiv p⟩

-- 17.12 帰納法の準備：一つ小さい全単射
example (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  exact ⟨TextII.smallerFinEquiv m n e⟩

-- 17.13 帰納法の基底段階
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)

-- 17.14 両方が後続の場合
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h

-- 17.15 帰納段階
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  intro n e
  cases n
  exact Fin.elim0 (e 0)
  exact TextII.finSizeSuccSucc m _ ih e

-- 17.16 要素数の一意性
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  revert m
  apply TextII.natInduction
  exact TextII.finSizeZero
  exact TextII.finSizeStep

-- 17.17 二つの番号付けの個数は等しい
example {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  exact TextII.finEquivSize m n (u.trans v.symm)

-- 17.18 既存定理による要素数の一致
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  exact Fintype.card_congr e

-- 17.19 部分集合の包含写像は単射
example {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  intro x y h
  apply Subtype.ext
  exact h

-- 17.20 有限集合の部分集合は有限
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

-- 17.21 部分集合の要素数は元の集合以下
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

-- 17.22 真部分集合の包含写像は全射でない
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  apply Set.ext
  intro x
  constructor
  intro hx
  exact True.intro
  intro hx
  rcases hs x with ⟨y, hy⟩
  rw [← hy]
  exact y.property

-- 17.23 真部分集合の要素数は真に小さい
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  apply Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S)
  exact TextII.inclusionInjective S
  exact TextII.inclusionNotSurj S hS

-- 17.24 番号の部分集合の番号付け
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

-- 17.25 終域を像に変更した写像は全射
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha

-- 17.26 有限集合の像は有限
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

-- 17.27 有限集合は真部分集合と全単射にならない
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  intro h
  rcases h with ⟨e⟩
  letI : Fintype α := Fintype.ofFinite α
  letI : Finite S := TextII.subsetFinite S
  letI : Fintype S := Fintype.ofFinite S
  have hlt := TextII.subsetCardLt S hS
  have heq := Fintype.card_congr e
  omega

-- 17.28 正の自然数を二倍する
example (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  rfl

-- 17.29 終域を正の偶数全体に変更する
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  rfl

-- 17.30 正の偶数への写像は単射
example : Function.Injective TextII.doubleToEvens := by
  intro a b hab
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  apply Subtype.ext
  omega

-- 17.31 正の偶数への写像は全射
example : Function.Surjective TextII.doubleToEvens := by
  intro y
  rcases y.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hn.symm

-- 17.32 正の自然数と正の偶数の全単射
example : Function.Bijective TextII.doubleToEvens := by
  constructor
  exact TextII.doubleEvensInjective
  exact TextII.doubleEvensSurjective

-- 17.33 1 は正の偶数に属さない
example : TextII.posOne ∉ TextII.positiveEvens := by
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega

-- 17.34 正の偶数全体は真部分集合
example : TextII.positiveEvens ≠ Set.univ := by
  intro h
  apply TextII.oneNotPositiveEven
  rw [h]
  exact Set.mem_univ TextII.posOne

-- 17.35 Dedekind無限なら無限
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective

-- 17.36 正の自然数全体は無限である
example : Infinite TextII.PosNat := by
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1

-- 17.37 三元集合と二元集合
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  intro h
  rcases h with ⟨e⟩
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  norm_num at heq

-- 17.38 任意の相異なる三元の要素数
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab

-- 17.39 三元集合と二元集合の間に全単射はない
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  simp only [Fintype.card_coe] at heq
  have hc := TextII.triplePairCards a b c hab hac hbc
  rcases hc with ⟨h3, h2⟩
  omega

-- 17.40 像へ制限しても単射
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg (fun y : Set.range f => y.val) hab

-- 17.41 像への全単射を作る
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩

-- 17.42 有限集合上の単射は全射
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

-- 17.43 Fin n への適用
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  exact TextII.finiteSelfSurjective f hf

-- 17.44 補充：自然数の後続写像は単射
example : Function.Injective Nat.succ := by
  intro a b hab
  omega

-- 17.45 総仕上げ：自然数の後続写像は全射でない
example : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega

-- 18.1 濃度の一致の定義
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  rfl

-- 18.2 全単射の存在と全単射性
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact ⟨e, e.bijective⟩
  intro h
  rcases h with ⟨f, hf⟩
  exact ⟨Equiv.ofBijective f hf⟩

-- 18.3 反射性
example (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩

-- 18.4 対称性
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

-- 18.5 推移性
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩

-- 18.6 有限型：要素数の一致から濃度の一致
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm

-- 18.7 有限型：濃度と要素数の一致
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact Fintype.card_congr e
  intro h
  exact TextII.cardEqToSize h

-- 18.8 単射を構造としてまとめる
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩

-- 18.9 後続写像は単射を与える
example : TextII.SizeLE ℕ ℕ := by
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective

-- 18.10 出発点の定義
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  rfl

-- 18.11 次の段階の定義
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  rfl

-- 18.12 すべての段階の和集合
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  exact Set.mem_iUnion

-- 18.13 A* は合成写像について閉じている
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  exact ⟨a, hn, rfl⟩

-- 18.14 A* の外では g の原像が存在する
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  classical
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr

-- 18.15 条件分岐：A* の中での値
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  classical
  unfold TextII.sbMap
  rw [dite_eq_left ha]

-- 18.16 条件分岐：A* の外での値
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  classical
  unfold TextII.sbMap
  rw [dite_eq_right ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

-- 18.17 単射性の準備：両方とも中側
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq

-- 18.18 単射性の準備：両方とも外側
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h

-- 18.19 単射性の核心：中側と外側の衝突はない
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  intro heq
  rw [TextII.sbInside f g a ha] at heq
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  have hm := TextII.sbStarClosed f g a ha
  rw [hab] at hm
  exact hb hm

-- 18.20 構成した写像は単射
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

-- 18.21 全射性の準備：後続段階から一つ戻る
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq

-- 18.22 全射性の準備：g(b) が中側なら一つ戻れる
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn

-- 18.23 全射性の準備：g(b) が中側の場合
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq

-- 18.24 全射性の準備：g(b) が外側の場合
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb

-- 18.25 構成した写像は全射
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  classical
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb

-- 18.26 Schröder–Bernsteinの定理
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg

-- 18.27 自然数の例：A₀ は0だけ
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

-- 18.28 自然数の例：Aₙ₊₁ の形
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  apply Set.ext
  intro a
  simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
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

-- 18.29 自然数の例：集合族を帰納法で求める
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  revert n
  apply TextII.natInduction
  exact TextII.succStageZero
  exact TextII.succStageStep

-- 18.30 自然数の例：A* の元は偶数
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

-- 18.31 自然数の例：奇数は A* の外側
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega

-- 18.32 自然数の例：隣り合う二数を交換する
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  have ho := TextII.succOddOutside n
  constructor
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  omega

-- 18.33 半開区間から閉区間への単射
example : Function.Injective TextII.halfToClosed := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

-- 18.34 縮小写像の値が半開区間に属する
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]

-- 18.35 閉区間から半開区間への単射
example : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  linarith

-- 18.36 半開区間と閉区間の濃度は等しい
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

-- 18.37 濃度の比較：反射性
example (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h

-- 18.38 濃度の比較：推移性
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective

-- 18.39 濃度の比較：反対称性に対応する性質
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  rcases hab with ⟨f⟩
  rcases hba with ⟨g⟩
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩

-- 18.40 濃度の一致なら二方向の単射が存在する
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  rcases h with ⟨e⟩
  constructor
  exact TextII.sizeLEOfInj e e.injective
  exact TextII.sizeLEOfInj e.symm e.symm.injective

-- 18.41 濃度の一致と二方向の大小
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  constructor
  exact TextII.sameSizeToLE
  intro h
  exact TextII.sizeLEAntisymm h.1 h.2

-- 18.42 有限型の大小：番号の包含写像
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun x : Fin n => x.val) hab

-- 18.43 有限型：要素数の大小から濃度の大小
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab

-- 18.44 有限型：濃度の大小と要素数の大小
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨f⟩
  exact Fintype.card_le_of_injective f f.injective
  intro h
  exact TextII.cardLEToSize h

-- 18.45 有限型：濃度の狭義不等式
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega

-- 18.46 正の自然数から整数への単射
example : Function.Injective TextII.posToInt := by
  intro a b hab
  apply Subtype.ext
  change (a.val : ℤ) = (b.val : ℤ) at hab
  omega

-- 18.47 符号化の値は正
example (z : ℤ) : 0 < TextII.intCode z := by
  by_cases hz : 0 ≤ z
  unfold TextII.intCode
  rw [ite_eq_left hz]
  omega
  unfold TextII.intCode
  rw [ite_eq_right hz]
  omega

-- 18.48 整数の符号化は単射
example : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_right hb] at hab
  omega

-- 18.49 型変換で値は失われない
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))

-- 18.50 自然数に変換しても正
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega

-- 18.51 正の自然数の値を整数で読む
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  exact TextII.intCodeCast z

-- 18.52 整数から正の自然数への単射
example : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h

-- 18.53 自然数と整数の濃度は等しい
example : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj

-- 19.1 可算性の定義
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  exact countable_iff_exists_injective α

-- 19.2 有限型も可算である
example : Countable (Fin 3) := by
  apply (countable_iff_exists_injective (Fin 3)).mpr
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  intro a b hab
  apply Fin.ext
  exact hab

-- 19.3 単射による可算性
example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  apply (countable_iff_exists_injective α).mpr
  refine ⟨g ∘ f, ?_⟩
  exact TextII.compInjective f g hf hg

-- 19.4 可算集合の部分集合
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

-- 19.5 可算無限性の定義
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  rfl

-- 19.6 可算かつ無限なら可算無限
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

-- 19.7 可算無限なら可算
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective

-- 19.8 可算なら有限または可算無限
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

-- 19.9 整数の番号は非負
example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  by_cases hz : 0 < z
  unfold TextII.intRankZ
  rw [ite_eq_left hz]
  omega
  unfold TextII.intRankZ
  rw [ite_eq_right hz]
  omega

-- 19.10 整数の番号付けの具体例
example : TextII.intRank (-2) = 4 := by
  decide

-- 19.11 番号を整数に戻す
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  unfold TextII.intRank
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)

-- 19.12 整数の番号付けは単射
example : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_right hb] at hab
  omega

-- 19.13 自然数への番号付けは単射
example : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h

-- 19.14 偶数番号の原像
example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, ite_eq_right hz] at h
  omega

-- 19.15 奇数番号の原像
example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, ite_eq_left hz] at h
  omega

-- 19.16 整数の番号付けは全射
example : Function.Surjective TextII.intRank := by
  intro k
  by_cases hk : k % 2 = 0
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

-- 19.17 整数は可算無限
example : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩

-- 19.18 三角数の計算
example : TextII.tri 4 = 10 := by
  rfl

-- 19.19 三角数の公式：帰納段階
example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  rw [TextII.tri]
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring

-- 19.20 三角数の公式：帰納法
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  revert n
  apply TextII.natInduction
  rfl
  exact TextII.triTwiceStep

-- 19.21 三角数の単調性
example : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega

-- 19.22 対角線による番号付けの例
example : TextII.diagCode (1, 2) = 7 := by
  rfl

-- 19.23 異なる対角線の番号は重ならない
example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  rw [TextII.tri] at ht
  simp only [TextII.diagCode]
  omega

-- 19.24 等しい番号なら同じ対角線
example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  by_contra hn
  by_cases hl : a + b < c + d
  have ht := TextII.diagSeparated a b c d hl
  omega
  have hg : c + d < a + b := by omega
  have ht := TextII.diagSeparated c d a b hg
  omega

-- 19.25 対角線の番号付けは単射
example : Function.Injective TextII.diagCode := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hs := TextII.diagSame a b c d h
  simp only [TextII.diagCode] at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  rw [ha, hb]

-- 19.26 全射性の準備：次の対角線へ
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  change TextII.tri (a + 0) + a = k at h
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  change TextII.tri a + (a + 1) = k + 1
  omega

-- 19.27 全射性の準備：同じ対角線を進む
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  change TextII.tri (a + (b + 1)) + a = k at h
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega

-- 19.28 全射性：帰納段階
example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

-- 19.29 対角線の番号付けは全射
example : Function.Surjective TextII.diagCode := by
  unfold Function.Surjective
  apply TextII.natInduction
  exact ⟨(0, 0), rfl⟩
  exact TextII.diagSurjStep

-- 19.30 自然数の組は可算無限
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩

-- 19.31 最初の番号に対応する値
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)

-- 19.32 最初の番号の最小性
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn

-- 19.33 最初の番号を取る写像は単射
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  intro a b hab
  have h := congrArg e hab
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  exact h

-- 19.34 全射による列挙から可算性
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)

-- 19.35 可算集合の像は可算
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

-- 19.36 非空集合の可算性と列挙
example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  constructor
  intro hc
  letI : Countable α := hc
  exact exists_surjective_nat α
  intro h
  rcases h with ⟨e, he⟩
  exact TextII.countableFromEnumeration e he

-- 19.37 空集合には自然数からの写像がない
example : ¬ Nonempty (ℕ → Fin 0) := by
  intro h
  rcases h with ⟨e⟩
  exact Fin.elim0 (e 0)

-- 19.38 正の自然数を正の有理数に変換する
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property

-- 19.39 正の有理数の分子は正
example (r : TextII.PosRat) : 0 < r.val.num := by
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  by_contra hn
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  rw [Rat.num_div_den] at hbad
  exact (not_le_of_gt r.property) hbad

-- 19.40 正の有理数への分数写像は全射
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

-- 19.41 正の有理数は可算
example : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj

-- 19.42 符号付き分数写像は全射
example : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r

-- 19.43 有理数全体は可算
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj

-- 19.44 自然数から有理数への単射
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h

-- 19.45 有理数は可算無限
example : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

-- 19.46 有理数の稠密性
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  linarith
  linarith

-- 19.47 可算個の可算集合の和
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA

-- 19.48 依存する直積から和集合への全射
example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  intro x
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  apply Subtype.ext
  rfl

-- 19.49 三元集合との直積の単射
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

-- 19.50 三元集合との直積の全射
example : Function.Surjective TextII.block3 := by
  intro m
  have hm : m % 3 < 3 := by omega
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  change 3 * (m / 3) + m % 3 = m
  omega

-- 19.51 可算無限性
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

-- 19.52 分母固定の集合は可算
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

-- 19.53 すべての分母の和集合
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  apply Set.ext
  intro r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

-- 19.54 可算和による有理数の可算性
example : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h

-- 19.55 共通列挙規則の全射性
example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  simp only [TextII.commonEnumeration]
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r

-- 19.56 総仕上げ：共通列挙規則から可算性
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.commonEnumerationSurj

open scoped Topology BigOperators

-- 20.1 0–1無限列の成分
example (n : ℕ) : TextII.zeroSeq n = false := by
  rfl

-- 20.2 交互に現れる0と1
example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  constructor
  decide
  decide

-- 20.3 0–1無限列全体は空でない
example : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩

-- 20.4 反転した値は元と異なる
example (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

-- 20.5 対角成分の反転
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)

-- 20.6 対角線で作った列は各列と異なる
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  exact TextII.exercise20_3 f n hn

-- 20.7 どの列挙も全射ではない
example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm

-- 20.8 0–1無限列全体は非可算
example : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf

-- 20.9 非可算性は単射の終域に伝わる
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)

-- 20.10 実数に変換した桁の範囲
example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]

-- 20.11 幾何級数の収束
example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  apply TextII.geometricConverges
  norm_num
  norm_num

-- 20.12 重みの級数も収束する
example : Summable TextII.weight := by
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable

-- 20.13 重みの非負性
example (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity

-- 20.14 三進級数の各項は非負
example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  apply mul_nonneg
  exact TextII.weightNonneg n
  exact (TextII.digitBounds (s n)).1

-- 20.15 三進級数の各項は重み以下
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have hd := (TextII.digitBounds (s n)).2
  have hw := TextII.weightNonneg n
  have h := mul_le_mul_of_nonneg_left hd hw
  rw [mul_one] at h
  exact h

-- 20.16 比較判定法で三進級数の収束を示す
example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  apply TextII.compareSeries TextII.weightSummable
  exact TextII.termNonneg s
  exact TextII.termLe s

-- 20.17 重みの無限和は1
example : (∑' n : ℕ, TextII.weight n) = 1 := by
  unfold TextII.weight
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  norm_num

-- 20.18 三進級数の値は0以上1以下
example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  exact TextII.termNonneg s
  exact TextII.termLe s

-- 20.19 尾部の第n成分
example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  rfl

-- 20.20 添字を一つずらした項
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring

-- 20.21 尾部の級数の和
example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  exact TextII.termShift s

-- 20.22 三進級数を先頭と尾部に分解する
example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  unfold TextII.ternary
  rw [TextII.firstTerm (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]

-- 20.23 先頭が0なら値は1/3以下
example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  rw [TextII.codingZeroPrefix s h]
  apply TextII.codingLowerThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2

-- 20.24 先頭が1なら値は2/3以上
example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  rw [TextII.codingOnePrefix s h]
  apply TextII.codingUpperThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1

-- 20.25 異なる先頭なら三進級数の値も異なる
example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith

-- 20.26 値が等しければ先頭が等しい
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl

-- 20.27 値の一致は尾部でも維持される
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  exact TextII.codingCancelPrefix _ _ _ h

-- 20.28 成分一致の帰納段階
example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

-- 20.29 数学的帰納法で全成分の一致を得る
example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  revert n
  apply TextII.natInduction
  exact TextII.headEq
  exact TextII.digitEqStep

-- 20.30 三進級数による写像は単射
example : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h

-- 20.31 実数は非可算
example : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

-- 20.32 閉区間への写像も単射
example : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  exact TextII.ternaryInj heq

-- 20.33 閉区間 [0,1] は非可算
example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

-- 20.34 自然数から実数への単射
example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

-- 20.35 自然数の濃度は実数の濃度より真に小さい
example : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

-- 20.36 実数内の有理数全体は可算
example : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

-- 20.37 有理数と無理数の和は全実数
example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  apply Set.ext
  intro x
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]

-- 20.38 無理数は非可算
example : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

-- 20.39 1の位置を部分集合にする
example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  rfl

-- 20.40 列を集合に変換して復元する
example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

-- 20.41 集合を列に変換して復元する
example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  apply Set.ext
  intro n
  simp [TextII.bitsToSet, TextII.setToBits]

-- 20.42 0–1無限列と冪集合の濃度は等しい
example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  exact ⟨TextII.bitsSetEquiv⟩

-- 20.43 対角線論法を集合の言葉で表す
example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  apply Set.ext
  intro n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide

-- 20.44 総仕上げ：自然数の冪集合は非可算
example : ¬ Countable (Set ℕ) := by
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable

universe cantorU

-- 21.1 冪集合への所属条件
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

-- 21.2 集合は自身の冪集合に属する
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  intro x hx
  exact hx

-- 21.3 対角集合への所属条件
example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl

-- 21.4 論理の準備：P と否定の同値から否定を得る
example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp

-- 21.5 命題とその否定は同値にならない
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp

-- 21.6 対角集合はどの像とも異なる
example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

-- 21.7 対角集合は写像の像に含まれない
example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm

-- 21.8 冪集合への全射は存在しない
example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm

-- 21.9 自分自身は一元集合に属する
example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  exact Set.mem_singleton_iff.mpr rfl

-- 21.10 一元集合への写像は単射
example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  exact Set.mem_singleton_iff.mp ha

-- 21.11 冪集合の濃度は元の集合以上
example (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩

-- 21.12 冪集合との全単射は存在しない
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

-- 21.13 Cantorの定理
example (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α

-- 21.14 空集合の冪集合は空ではない
example : Nonempty (Set Empty) := by
  exact ⟨(∅ : Set Empty)⟩

-- 21.15 空集合の部分集合は空集合だけ
example (S : Set Empty) : S = ∅ := by
  apply Set.ext
  intro x
  cases x

-- 21.16 空集合にもCantorの定理が成立
example : TextII.SizeLT Empty (Set Empty) := by
  exact TextII.cantorStrict Empty

-- 21.17 三元集合の例：対角集合を計算
example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

-- 21.18 三元集合の例：対角集合はどの像とも異なる
example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x

-- 21.19 冪集合をもう一度取ると濃度は増える
example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  exact TextII.cantorStrict (Set α)

-- 21.20 冪集合の階層をさらに進める
example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  exact TextII.cantorStrict (Set (Set α))

-- 21.21 濃度には最大のものがない
example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩

-- 21.22 二元集合から冪集合への単射
example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  exact TextII.cantorSingletonInj

-- 21.23 Cantorの定理による証明
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  exact TextII.cantorNoEquiv Bool

-- 21.24 二元集合の要素数は2
example : Fintype.card Bool = 2 := by
  decide

-- 21.25 二元集合の冪集合の要素数は4
example : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

-- 21.26 要素数による全単射の不存在
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega

-- 21.27 対角集合を求める
example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

-- 21.28 二つの像と異なる
example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

-- 21.29 復号写像：原像がない場合
example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  classical
  unfold TextII.cantorDecode
  rw [dite_eq_right hx]

-- 21.30 単射で符号化した集合を復元できる
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  classical
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dite_eq_left hex]
  apply hi
  exact Classical.choose_spec hex

-- 21.31 復号写像は全射
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

-- 21.32 発展：冪集合から元の集合への単射は存在しない
example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

-- 21.33 総仕上げ：逆方向のEmbeddingも存在しない
example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective

-- 22.1 限定された集合形成：所属条件
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl

-- 22.2 限定して作った集合は元の集合の部分集合
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  exact hx.1

-- 22.3 限定した集合に属することを証明する
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  apply (TextII.memRestrictSet A P x).mpr
  exact ⟨hx, hp⟩

-- 22.4 具体例：2は限定した集合に属する
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  norm_num

-- 22.5 具体例：−2は条件を満たさない
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  norm_num

-- 22.6 具体例：4は出発点の集合に属さない
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  norm_num

-- 22.7 型で限定された内包的記法
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  rfl

-- 22.8 写像のグラフへの所属
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  rfl

-- 22.9 グラフは直積の冪集合の元
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  intro p hp
  exact True.intro

-- 22.10 Russellの条件に自分自身を代入する
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R

-- 22.11 Russellの逆理：仮定から矛盾
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h

-- 22.12 Russellの条件を満たす対象は存在しない
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR

-- 22.13 無制限な内包からRussellの条件を得る
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)

-- 22.14 無制限な内包原理は成立しない
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex

-- 22.15 無制限な内包を仮定すると普遍集合が得られる
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl

-- 22.16 限定されたRussellの条件
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x

-- 22.17 補充演習A：R(A)はAの部分集合
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1

-- 22.18 限定されたRussellの対象も自己所属しない
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR

-- 22.19 追加仮定の下で自己所属と否定が同値になる
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h

-- 22.20 R(A)はAの元ではない
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi

-- 22.21 部分集合であることと元でないことは両立する
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR

-- 22.22 具体例：空集合は空集合だけを含む集合に属する
example : TextII.toyMem false true := by
  exact ⟨rfl, rfl⟩

-- 22.23 具体例：二つの対象に自己所属はない
example (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]

-- 22.24 具体例：R(A)=Aとなる場合
example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1

-- 22.25 具体例：包含と非所属を同時に証明する
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

-- 22.26 補充演習B：限定された集合形成から普遍集合を否定する
example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)

-- 22.27 補充演習C：Russellの逆理を直接証明する
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  have hp : E R R := hi.mpr hn
  exact hn hp

-- 23.1 外延性公理を適用する
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h

-- 23.2 通常のLeanの集合の外延性
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  apply Set.ext
  exact h

-- 23.3 外延性から空集合の一意性
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  apply hExt A B
  intro x
  constructor
  intro hx
  exact False.elim (hA x hx)
  intro hx
  exact False.elim (hB x hx)

-- 23.4 対の公理：二つの元を集める
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  rcases hPair a b with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  constructor
  exact (hC a).mpr (Or.inl rfl)
  exact (hC b).mpr (Or.inr rfl)

-- 23.5 対の公理から一元集合の存在
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  exact ((hC x).mp hx).elim id id
  intro hx
  exact (hC x).mpr (Or.inl hx)

-- 23.6 二つの集合の和：所属の順方向
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  rcases (hC D).mp hDC with hDA | hDB
  left
  rw [hDA] at hxD
  exact hxD
  right
  rw [hDB] at hxD
  exact hxD

-- 23.7 二つの集合の和：所属の逆方向
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  apply (hS x).mpr
  rcases hx with hxA | hxB
  refine ⟨A, ?_, hxA⟩
  exact (hC A).mpr (Or.inl rfl)
  refine ⟨B, ?_, hxB⟩
  exact (hC B).mpr (Or.inr rfl)

-- 23.8 対と和集合の公理から二集合の和の存在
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

-- 23.9 抽象的な部分集合の反射性
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx

-- 23.10 冪集合公理：集合自身は冪集合の元
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A

-- 23.11 型付き集合における分出
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl

-- 23.12 分出で作られた対象は出発点の部分集合
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1

-- 23.13 分出と無制限な内包の違い
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR

-- 23.14 共通部分の存在
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A

-- 23.15 差集合の存在
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A

-- 23.16 分出から空集合の存在
example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hSep A with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x hx
  have hn : x ≠ x := ((he x).mp hx).2
  exact hn rfl

-- 23.17 置換の準備：恒等対応の一意存在
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy

-- 23.18 置換の準備：各入力で一意に定まる
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x

-- 23.19 置換公理図式：恒等対応の値全体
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

-- 23.20 通常のLeanでの像の存在
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  refine ⟨f '' A, ?_⟩
  intro y
  rfl

-- 23.21 集合論的後者：元の集合自身が属する
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl

-- 23.22 無限公理から空集合の存在
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩

-- 23.23 無限公理：後者について閉じていること
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩

-- 23.24 無限と分出から空集合を得る
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact TextII.emptyExistsFromSeparation E I hSep

-- 23.25 補充演習：空集合の一意存在
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he

-- 23.26 正則性公理：共通の元を持たない元
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA

-- 23.27 対と正則性から自己所属の不存在
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  intro hxx
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr rfl
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  have hzx : z = x := (hC z).mp hzC
  rw [hzx] at hz
  exact hz x hxx hxC

-- 23.28 二つの集合の所属循環は存在しない
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  rw [hzx] at hz
  exact hz y hyx hyC
  rw [hzy] at hz
  exact hz x hxy hxC

-- 23.29 二元循環を持つ対象の不存在
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy

-- 23.30 正則性：すべての元に内部の先行元があることは不可能
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA

-- 23.31 無限降下：列の値全体の内部に先行元が存在する
example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  intro x hx
  rcases (hX x).mp hx with ⟨n, hn⟩
  refine ⟨s (n + 1), ?_, ?_⟩
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  rw [hn]
  exact hStep n

-- 23.32 発展：値全体の存在を仮定した無限降下の排除
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp

-- 23.33 選択の原理：非空型から定数関数を作る
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h

-- 23.34 選択の原理：非空型の族から同時に選ぶ
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)

-- 23.35 明示的な規則による選択
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Or.inl rfl

-- 24.1 選択関数の条件
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i

-- 24.2 有限集合族から具体的に選ぶ
example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  intro i
  cases i
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

-- 24.3 空集合を含む族には選択関数がない
example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  intro he
  rcases he with ⟨c, hc⟩
  have hi : c i ∈ A i := hc i
  rw [h] at hi
  exact hi

-- 24.4 空の添字集合なら選択関数は存在する
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨fun i => Empty.elim i, ?_⟩
  intro i
  exact Empty.elim i

-- 24.5 一般の選択：選んだ元が条件を満たす
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)

-- 24.6 一般の選択関数の存在
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h

-- 24.7 選んだ元は集合族の和集合に属する
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩

-- 24.8 終域を和集合に変更する
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  exact hc i

-- 24.9 有限選択：帰納法の基底段階
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i

-- 24.10 有限選択：先頭と残りを組み合わせる
example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  intro i
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  rw [Fin.cases_zero]
  exact hx
  intro j
  rw [Fin.cases_succ]
  exact hc j

-- 24.11 有限選択：帰納段階
example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  intro A hA
  rcases hA 0 with ⟨x, hx⟩
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  refine ⟨Fin.cases x c, ?_⟩
  exact TextII.choiceConsValid n A x c hx hc

-- 24.12 有限個の選択関数の存在：数学的帰納法
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  revert n
  apply TextII.natInduction
  exact TextII.finiteChoiceZero
  exact TextII.finiteChoiceStep

-- 24.13 自然数の非空部分集合には最小元がある
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx

-- 24.14 明示的な選択：閉区間の中点
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  constructor
  linarith
  linarith

-- 24.15 一般の選択を可算族に特殊化する
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA

-- 24.16 隣接する自然数から小さい方を選ぶ
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

-- 24.17 集合から添字が一意に決まる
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

-- 24.18 整数の通常の順序は整列順序でない
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega

-- 24.19 最小元の候補を半分にする
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  linarith [hm.1]
  linarith [hm.2]

-- 24.20 半開区間には最小元がない
example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  linarith [hm.1]

-- 24.21 閉区間の中で正の元を半分にする
example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  constructor
  linarith [hm]
  linarith [hbound.2]

-- 24.22 閉区間の通常の順序は整列順序でない
example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : {x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, h1⟩, by norm_num⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith

-- 24.23 三元集合の真部分集合に空集合が含まれる
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx

-- 24.24 鎖の二つの元は比較可能
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY

-- 24.25 鎖の極大元は鎖の上界になる
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX

-- 24.26 有限非空の鎖は極大元を持つ
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne

-- 24.27 全ての鎖が上界を持つ
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)

-- 24.28 Zornの補題：三元集合の真部分集合の極大元
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound

-- 24.29 整列順序の最小元による選択：証人の性質
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))

-- 24.30 最小元を選ぶと選択関数になる
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1

-- 24.31 反対称性から最小元は一意
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba

-- 24.32 最小元の存在条件から選択関数の存在
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA

-- 24.33 発展：零イデアルは真のイデアル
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

-- 24.34 鎖の合併：0を含む
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩

-- 24.35 鎖の合併：加法の閉性
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  rcases hC.total hI hJ with hIJ | hJI
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩

-- 24.36 鎖の合併：環の元による乗法の閉性
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

-- 24.37 鎖の合併：1を含まない
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J

-- 24.38 非空の鎖の合併は真のイデアル
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.idealUnionZero C hP hne
  intro a b ha hb
  exact TextII.idealUnionAdd C hP hC a b ha hb
  intro r a ha
  exact TextII.idealUnionMul C hP r a ha
  exact TextII.idealUnionNotOne C hP

-- 24.39 合併は族の各元を含む
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

-- 24.40 反例：2の倍数と3の倍数の和集合はイデアルでない
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h5 := h.2.1 2 3 h2 h3
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  norm_num at h5

-- 24.41 任意の真のイデアルの鎖は上界を持つ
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

-- 24.42 Zornの補題による極大イデアルの存在
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound

-- 25.1 集合自身は後者に属する
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl

-- 25.2 元の集合の元は後者にも属する
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy

-- 25.3 1 の唯一の元は0
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]

-- 25.4 2 の元は0と1
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ _
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]

-- 25.5 3 の元は0、1、2
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ _
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]

-- 25.6 1 は2の元
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

-- 25.7 1 は2の部分集合
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

-- 25.8 帰納的集合は1と2を含む
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩

-- 25.9 3 は0、1、2のどれでもない
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hNo (TextII.threeOf z s)
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  rcases h with h0 | h1 | h2
  exact Or.inl (Or.inl h0)
  exact Or.inl (Or.inr h1)
  exact Or.inr h2

-- 25.10 0、1、2だけの集合は帰納的でない
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro hI
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by simp
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  exact TextII.threeNotMember E z s hz hs hNo h3

-- 25.11 出発点 I 自身も候補に含まれる
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  constructor
  intro x hx
  exact hx
  exact hI

-- 25.12 共通部分 ω への所属条件
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  constructor
  intro hx J hJI hJ
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  intro hx
  apply Set.mem_sInter.mpr
  intro J hJ
  exact hx J hJ.1 hJ.2

-- 25.13 ω は0を含む
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1

-- 25.14 ω は後者について閉じている
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I (s x)).mpr
  intro J hJI hJ
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  exact hJ.2 x hxJ

-- 25.15 ω 自身は帰納的集合
example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  constructor
  exact TextII.omegaZero z s I
  intro x hx
  exact TextII.omegaSucc z s I x hx

-- 25.16 ω は出発点 I の部分集合
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

-- 25.17 帰納的集合の共通部分も帰納的
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

-- 25.18 共通部分は左側の集合の部分集合
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1

-- 25.19 ω は任意の帰納的集合の部分集合
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  intro x hx
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  exact h.2

-- 25.20 ω は最初の帰納的集合の選び方に依存しない
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  apply Set.Subset.antisymm
  apply TextII.omegaSubsetAny z s I _ hI
  exact TextII.omegaInductive z s K
  apply TextII.omegaSubsetAny z s K _ hK
  exact TextII.omegaInductive z s I

-- 25.21 最小性から集合の形の数学的帰納法
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA

-- 25.22 性質 P を満たす ω の元を集める
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1

-- 25.23 基底段階と帰納段階から帰納的集合を作る
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

-- 25.24 数学的帰納法を最小性から導く
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  have hsub := TextII.omegaPredicateSubset z s I P
  have hind := TextII.omegaPredicateInductive z s I P h0 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  intro n hn
  rw [← heq] at hn
  exact hn.2

-- 25.25 0 の元はすべて ω に属する
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)

-- 25.26 後者の元も ω に属する
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  intro x hx
  rcases (hs n x).mp hx with hm | heq
  exact ih x hm
  rw [heq]
  exact hn

-- 25.27 自然数の元は自然数
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs

-- 25.28 1からの帰納法：0を追加しても ω の部分集合
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  intro x hx
  rcases hx with ha | heq
  exact (hSub ha).1
  rw [heq]
  exact TextII.omegaZero z s I

-- 25.29 1からの帰納法：0を追加した集合は帰納的
example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  constructor
  exact Or.inr rfl
  intro n hn
  rcases hn with ha | heq
  exact Or.inl (hStep n ha)
  rw [heq]
  exact Or.inl h1

-- 25.30 1から始まる数学的帰納法
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  have hsub := TextII.adjoinZeroSubset z s I A hSub
  have hind := TextII.adjoinZeroInductive z s A h1 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  apply Set.Subset.antisymm
  exact hSub
  intro x hx
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  rw [← heq] at hxO
  rcases hxO with ha | hz
  exact ha
  exact False.elim (hx.2 hz)

-- 25.31 教材用モデル：0には元がない
example : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega

-- 25.32 教材用モデル：後者の所属条件
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega

-- 25.33 Peanoの性質：後者は0にならない
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx

-- 25.34 後者が等しく元が異なるなら所属が成立する
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  rcases (hs y x).mp hx with hm | heq
  exact hm
  exact False.elim (hne heq)

-- 25.35 Peanoの性質：後者写像は単射
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  classical
  intro x y h
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  exact hCycle x y ⟨hxy, hyx⟩

-- 25.36 正則性公理から後者の単射性を得る
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y

-- 25.37 通常の自然数：後者は0にならない
example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n

-- 25.38 通常の自然数：後者の等号から元の等号
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact TextII.succInjective h

-- 25.39 再帰による加法：0を加える
example (n : ℕ) : TextII.addRec n 0 = n := by
  rfl

-- 25.40 再帰による加法：後者を加える
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl

-- 25.41 再帰規則だけで2+2=4
example : TextII.addRec 2 2 = 4 := by
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

-- 25.42 自作の加法と通常の加法：基底段階
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]

-- 25.43 自作の加法と通常の加法：帰納段階
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]

-- 25.44 総仕上げ：自作の加法は通常の加法と一致する
example (n k : ℕ) : TextII.addRec n k = n + k := by
  revert k
  apply TextII.natInduction
  exact TextII.addRecEqZero n
  exact TextII.addRecEqStep n

-- 26.1 形式的な差の同値性
example : TextII.intRel (3, 1) (5, 3) := by
  rw [TextII.intRel_iff]
  norm_num

-- 26.2 整数の関係：反射性
example (p : TextII.IntPair) : TextII.intRel p p := by
  rw [TextII.intRel_iff]
  exact Nat.add_comm p.1 p.2

-- 26.3 整数の関係：対称性
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  omega

-- 26.4 整数の関係：推移性
example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  rw [TextII.intRel_iff] at hpq
  rw [TextII.intRel_iff] at hqr
  rw [TextII.intRel_iff]
  omega

-- 26.5 同値関係から商型の等号
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h

-- 26.6 商型の等号から同値関係
example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h

-- 26.7 整数2の二つの表現
example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample

-- 26.8 整数−3の二つの表現
example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num

-- 26.9 整数加法は代表元によらない
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  rw [TextII.intRel_iff] at hp
  rw [TextII.intRel_iff] at hq
  simp only [TextII.intRel_iff, TextII.intAddPair]
  omega

-- 26.10 商型上の加法の計算
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl

-- 26.11 加法の結果を整数5として表す
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num

-- 26.12 第一代表元の取り替え
example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intMul_balance]
  rw [h]

-- 26.13 代表元の乗法は可換
example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  simp only [TextII.intMulPair]
  ring
  simp only [TextII.intMulPair]
  ring

-- 26.14 両方の代表元を取り替える
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  exact TextII.intMulLeft p p' q hp
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  exact TextII.intMulLeft q q' p' hq

-- 26.15 商型上の乗法の計算
example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl

-- 26.16 符号の反転も代表元によらない
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  exact h.symm

-- 26.17 整数の符号を反転する
example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl

-- 26.18 分母の非零条件
example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property

-- 26.19 有理数の関係：反射性
example (p : TextII.RatPair) : TextII.ratRel p p := by
  rw [TextII.ratRel_iff]
  ring

-- 26.20 有理数の関係：対称性
example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  rw [TextII.ratRel_iff] at h
  rw [TextII.ratRel_iff]
  linear_combination -h

-- 26.21 有理数の関係：非零分母による消去
example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  rw [TextII.ratRel_iff] at hp
  rw [TextII.ratRel_iff] at hq
  rw [TextII.ratRel_iff]
  apply mul_right_cancel₀ q.2.property
  linear_combination r.2.val * hp + p.2.val * hq

-- 26.22 1/2と2/4の一致
example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num

-- 26.23 反例の準備：第一の関係
example : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num

-- 26.24 反例の準備：第二の関係
example : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num

-- 26.25 分母零を許すと推移性が壊れる
example : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he

-- 26.26 発展：有理数の加法と第一代表元
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (q.2.val ^ 2) * hp

-- 26.27 発展：有理数の加法と第二代表元
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (p.2.val ^ 2) * hq

-- 26.28 有理数の加法は代表元によらない
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq

-- 26.29 発展：有理数の乗法と第一代表元
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (q.1 * q.2.val) * hp

-- 26.30 発展：有理数の乗法と第二代表元
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (p.1 * p.2.val) * hq

-- 26.31 有理数の乗法は代表元によらない
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq

-- 26.32 商型上の有理数：1/2+1/2
example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num

-- 26.33 商型上の有理数：1/2×2/1
example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num

-- 26.34 定数列はCauchy列
example (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  simp only [sub_self, abs_zero]
  exact hε

-- 26.35 Cauchy列の関係：反射性
example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp only [sub_self, abs_zero]
  exact hε

-- 26.36 Cauchy列の関係：対称性
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm (r.val n) (q.val n)]
  exact hN n hn

-- 26.37 誤差を半分ずつに分ける
example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith

-- 26.38 Cauchy列の関係：推移性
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

-- 26.39 Cauchy列の同値性から商型の等号
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h

-- 26.40 逆数は任意の正の誤差より小さくなる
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

-- 26.41 1に近づく列はCauchy列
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

-- 26.42 定数列1と近似列は同値
example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn

-- 26.43 異なるCauchy列が同じ実数を表す
example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel

-- 26.44 異なる定数列は同値でない
example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  exact (lt_irrefl _) he

-- 26.45 有理数の切断：非空
example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith

-- 26.46 有理数の切断：全体ではない
example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  exact lt_irrefl r

-- 26.47 有理数の切断：下方閉性
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  exact lt_trans hy hx

-- 26.48 有理数の切断：さらに大きい元
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith

-- 26.49 四条件を組み合わせる
example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.rationalCutNonempty r
  exact TextII.rationalCutProper r
  exact TextII.rationalCutDownward r
  exact TextII.rationalCutLarger r

-- 26.50 2未満の集合に最大元がない
example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2

-- 26.51 閉じた下方集合は切断でない
example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  exact (not_lt_of_ge hy) hlt

-- 26.52 平方根の切断：非空
example : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  rw [TextII.mem_sqrtCut]
  left
  exact le_refl 0

-- 26.53 平方根の切断：真部分集合
example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num

-- 26.54 平方根の切断は下に閉じている
example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  rw [TextII.mem_sqrtCut] at hx
  rw [TextII.mem_sqrtCut]
  by_cases h : y ≤ 0
  exact Or.inl h
  right
  have hx0 : 0 < x := by linarith
  have hs := hx.resolve_left (not_le_of_gt hx0)
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

-- 26.55 発展：更新式と元の差
example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

-- 26.56 発展：更新式の平方
example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

-- 26.57 更新式は元より大きい
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith

-- 26.58 更新式の平方も2未満
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

-- 26.59 平方根の切断には最大元がない
example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  intro q hq
  rw [TextII.mem_sqrtCut] at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs

-- 26.60 平方根2に対応するDedekind切断
example : TextII.IsCut TextII.sqrtCut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.sqrtCutNonempty
  exact TextII.sqrtCutProper
  exact TextII.sqrtCutDownward
  exact TextII.sqrtCutLarger

-- 26.61 有理数の切断：上界の条件
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  rw [TextII.mem_sqrtCut] at hx
  rcases hx with h | h
  linarith
  by_contra hn
  have hlt : s < x := lt_of_not_ge hn
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

-- 26.62 平方が2より大きいときの更新式
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  have hd := TextII.sqrtStepDiff s hs
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := TextII.sqrtStepSquare s hs
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact ⟨hp, by linarith, by linarith⟩

-- 26.63 発展：有理数には上限が存在しない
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

-- 26.64 自然数から自作整数への単射
example : Function.Injective TextII.natToMyInt := by
  intro n m h
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  change n + 0 = 0 + m at hr
  omega

-- 26.65 整数から自作有理数への単射
example : Function.Injective TextII.intToMyRat := by
  intro a b h
  unfold TextII.intToMyRat at h
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  change a * 1 = 1 * b at hr
  simp only [mul_one, one_mul] at hr
  exact hr

-- 26.66 有理数から自作実数への単射
example : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr

-- 27.1 1だけ移動する写像の左逆
example (n : ℤ) : (n + 1) - 1 = n := by
  omega

-- 27.2 1だけ移動する写像の右逆
example (n : ℤ) : (n - 1) + 1 = n := by
  omega

-- 27.3 全単射の情報を取り出す
example : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective

-- 27.4 逆写像との合成
example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n

-- 27.5 全単射でも加法を保たない
example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  intro h
  have h0 := h 0 0
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  norm_num at h0

-- 27.6 同じ全単射は順序を保つ
example : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega

-- 27.7 順序の保存と反映
example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega

-- 27.8 OrderIsoは順序の同値を持つ
example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  exact TextII.shiftOrderIff x y

-- 27.9 等号だけの関係は半順序
example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  refine ⟨?_, ?_, ?_⟩
  intro x
  rfl
  intro x y hxy hyx
  exact hxy
  intro x y z hxy hyz
  exact Eq.trans hxy hyz

-- 27.10 二元の鎖の反射性
example : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl

-- 27.11 二元の鎖の反対称性
example : TextII.RelAntisymm TextII.chainOrder := by
  intro x y hxy hyx
  rcases hxy with he | ⟨hx, hy⟩
  exact he
  rcases hyx with he | ⟨hyf, hxt⟩
  exact he.symm
  have hbad : false = true := hx.symm.trans hxt
  cases hbad

-- 27.12 二元の鎖の推移性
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

-- 27.13 半順序の反例：正方向は順序を保つ
example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  intro x y hxy
  exact Or.inl hxy

-- 27.14 半順序の反例：逆方向は順序を保たない
example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  cases hbad

-- 27.15 全順序を定義域とする単射は順序を反映する
example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hyx : y < x := lt_of_not_ge hn
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  have he : f x = f y := le_antisymm hxy hfyx
  have heq : x = y := hf he
  exact hn (le_of_eq heq)

-- 27.16 全順序からの順序を保つ全単射の逆も順序を保つ
example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv

-- 27.17 部分型の元を構成する
example : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num

-- 27.18 偶数の加法についての閉性
example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  rcases x.property with ⟨m, hm⟩
  rcases y.property with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  ring

-- 27.19 整数から偶数全体への単射性
example : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  change 2 * m = 2 * n at hv
  omega

-- 27.20 整数から偶数全体への全射性
example : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  exact hn.symm

-- 27.21 整数と偶数全体は同じ濃度
example : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj

-- 27.22 2倍する写像は加法を保つ
example : TextII.PreservesAdd TextII.evenDouble := by
  intro m n
  apply Subtype.ext
  change 2 * (m + n) = 2 * m + 2 * n
  ring

-- 27.23 加法を保つ全単射の逆も加法を保つ
example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  intro u v
  apply e.injective
  rw [h (e.symm u) (e.symm v)]
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

-- 27.24 偶数から整数への逆写像も加法を保つ
example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  exact TextII.evenDoubleAdd

-- 27.25 AddEquivから加法の保存を取り出す
example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n

-- 27.26 2倍する写像は乗法を保たない
example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he

-- 27.27 1は偶数ではない
example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega

-- 27.28 乗法を保つ全射は1の像を左単位元に送る
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  rcases hs y with ⟨n, hn⟩
  have he := hm 1 n
  rw [one_mul, hn] at he
  exact he.symm

-- 27.29 乗法を保つ全射は存在しない
example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  change (f 1).val * 2 = 2 at he
  have hone : (f 1).val = 1 := by omega
  have hev := (f 1).property
  rw [hone] at hev
  exact TextII.oneNotEven hev

-- 27.30 整数と偶数全体は乗法について同型でない
example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm

-- 27.31 正の自然数の最小元は1
example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega

-- 27.32 順序を保つ全射は最小元を最小元に送る
example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  rcases hs y with ⟨x, hx⟩
  have hax : a ≤ x := ha x
  have hfx : f a ≤ f x := hm hax
  rw [hx] at hfx
  exact hfx

-- 27.33 正の自然数から整数への順序保存全射はない
example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega

-- 27.34 自然数と整数は通常の順序について同型でない
example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2

-- 27.35 同じ濃度でも順序同型とは限らない
example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.exercise18_5
  exact TextII.noOrderBijection

-- 27.36 加法同型関係の反射性
example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩

-- 27.37 加法同型関係の対称性
example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

-- 27.38 加法同型関係の推移性
example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩

-- 27.39 総仕上げ：整数と偶数全体は加法同型
example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩

-- 28.1 集合演算と要素追跡
example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb, hc⟩
  exact ⟨⟨ha, hb⟩, hc⟩
  intro hx
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨ha, hb, hc⟩

-- 28.2 実数には最大元がない
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

-- 28.3 より小さい正の実数の存在
example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith

-- 28.4 有理数解の不存在の二つの表現
example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h he
  rcases he with ⟨x, hx⟩
  exact h x hx

-- 28.5 単射なら像の共通部分の等式が成立
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have he : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf he
  rw [← hst] at ht
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

-- 28.6 像の等式から単射性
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

-- 28.7 像の共通部分と単射性の必要十分条件
example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T

-- 28.8 像と逆像の包含
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  change f x ∈ T at hx
  rw [hxy] at hx
  exact hx

-- 28.9 全射なら等式が成立
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.reviewImagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, hxy⟩
  refine ⟨x, ?_, hxy⟩
  change f x ∈ T
  rw [hxy]
  exact hy

-- 28.10 像と逆像の等式から全射性
example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  intro y
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  rw [← h Set.univ] at hy
  rcases hy with ⟨x, _, hxy⟩
  exact ⟨x, hxy⟩

-- 28.11 像と逆像の等式と全射性の必要十分条件
example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T

-- 28.12 同値類の等号と同値関係
example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  constructor
  intro h
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  rw [h] at ha
  exact ha
  intro hab
  ext x
  constructor
  intro hxa
  exact hr.trans hxa hab
  intro hxb
  exact hr.trans hxb (hr.symm hab)

-- 28.13 番号が正である
example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  cases b
  change 0 < 2 * n - 1
  omega
  change 0 < 2 * n
  omega

-- 28.14 奇数と偶数への振り分け
example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl

-- 28.15 番号から元の自然数とビットが決まる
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

-- 28.16 単射性
example : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2

-- 28.17 偶数の原像を構成する
example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < y.val / 2 := by omega
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  apply Subtype.ext
  change 2 * (y.val / 2) = y.val
  omega

-- 28.18 奇数の原像を構成する
example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < (y.val + 1) / 2 := by omega
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  apply Subtype.ext
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  omega

-- 28.19 全射性
example : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h

-- 28.20 具体的な全単射
example : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

-- 28.21 長さを固定すると有限
example (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance

-- 28.22 有限0–1列全体は可算
example : Countable TextII.BinaryWords := by
  infer_instance

-- 28.23 有限列の符号化を計算する
example : TextII.binaryCode [false, true] = 5 := by
  rfl

-- 28.24 空でない列の符号は正
example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  cases b
  change 0 < 2 * TextII.binaryCode l + 1
  omega
  change 0 < 2 * TextII.binaryCode l + 2
  omega

-- 28.25 同じ符号なら先頭と残りの符号が一致
example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  cases b <;> cases c
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩

-- 28.26 有限列の符号化：帰納法の基底段階
example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  intro r h
  rcases r with _ | ⟨b, r⟩
  rfl
  have hp := TextII.binaryCodeConsPos b r
  change 0 = TextII.binaryCode (b :: r) at h
  omega

-- 28.27 有限列の符号化：帰納段階
example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  intro r h
  rcases r with _ | ⟨c, r⟩
  have hp := TextII.binaryCodeConsPos b l
  change TextII.binaryCode (b :: l) = 0 at h
  omega
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  have hl := ih r ht
  rw [hbc, hl]

-- 28.28 有限列の符号化は単射
example : Function.Injective TextII.binaryCode := by
  unfold Function.Injective
  apply TextII.listInduction
  exact TextII.binaryCodeNil
  exact TextII.binaryCodeStep

-- 28.29 具体的な符号化による可算性
example : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable

-- 28.30 有限列全体と無限列全体の違い
example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable

-- 28.31 Cantorの定理と全単射の不存在
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

-- 28.32 Russellの逆理を二つの場合に分ける
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  have hp : E R R := hself.mpr hmem
  exact hmem hp

-- 28.33 商型上の整数の加法
example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  apply Quotient.sound
  change 6 + 0 = 6 + 0
  norm_num

-- 28.34 商型上の整数の乗法
example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  apply Quotient.sound
  change 11 + 3 = 14 + 0
  norm_num

-- 28.35 符号の反転は自身が逆写像
example (n : ℤ) : -(-n) = n := by
  ring

-- 28.36 符号反転は全単射
example : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective

-- 28.37 符号反転は加法を保つ
example : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring

-- 28.38 符号反転による加法同型
example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n

-- 28.39 符号反転は通常の順序を保たない
example : ¬ Monotone (fun n : ℤ => -n) := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  norm_num at he

-- 29.1 直積の成分を組み替える
example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩

-- 29.2 対角二点の所属
example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

-- 29.3 対角集合に交差する点はない
example : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

-- 29.4 直積を作る写像は一般には全射でない
example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01

-- 29.5 片方が一元集合なら全射になる
example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  apply Set.ext
  intro p
  rcases p with ⟨a,b⟩
  cases a
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  simp

-- 29.6 商型の代表元に対する計算規則
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

-- 29.7 商型上の単射性から同値関係を得る
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq

-- 29.8 同じ値なら同値という条件から単射性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  exact Quotient.sound (hf a b hxy)

-- 29.9 商型上の単射性の必要十分条件
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h

-- 29.10 商型上の全射性から元の全射性
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩

-- 29.11 商型上の全射性の必要十分条件
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h

-- 29.12 商型を経由しても像は変わらない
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

-- 29.13 像の元の等号からファイバーの同値関係
example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg (fun y : Set.range f => y.val) h

-- 29.14 単射条件を使って商型から像への単射を再構成
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h

-- 29.15 全射条件を使って商型から像への全射を再構成
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f

-- 29.16 商型から像への全単射
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f

-- 29.17 商型と像の全単射は代表元の値を保つ
example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl

-- 29.18 有限列から有限集合への写像は全射
example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  exact Finset.toList_toFinset S

-- 29.19 可算型の有限列全体は可算
example (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance

-- 29.20 可算型の有限集合全体は可算
example (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable

-- 29.21 有限集合への変換で元の集合を復元する
example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  exact Set.Finite.coe_toFinset S.property

-- 29.22 有限部分集合から有限集合への変換は単射
example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he := congrArg (fun U : Finset α => (U : Set α)) h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he

-- 29.23 有限部分集合全体は可算
example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable

-- 29.24 実数直線から実数平面への単射
example : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg (fun p : ℝ × ℝ => p.1) h

-- 29.25 有理数の列挙の存在
example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

-- 29.26 選んだ有理数の列挙は全射
example : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration

-- 29.27 異なる実数の間に現れる列挙の添字
example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩

-- 29.28 比較条件が偽ならビットは0
example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]

-- 29.29 比較条件が真ならビットは1
example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]

-- 29.30 異なる実数は比較列で区別できる
example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

-- 29.31 実数から無限0–1列への単射
example : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

-- 29.32 偶数添字から第一の列を復元する
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

-- 29.33 奇数添字から第二の列を復元する
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

-- 29.34 無限列の交互配置は単射
example : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he := congrFun h (2 * n)
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he := congrFun h (2 * n + 1)
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he

-- 29.35 二つの実数を比較列の組へ送る単射
example : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

-- 29.36 実数平面から実数直線への単射
example : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h

-- 29.37 実数平面と実数直線の濃度は等しい
example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

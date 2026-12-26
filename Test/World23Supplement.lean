import Game.Topics.ZFCAxioms

/-! 第23回の補助教材。分出・後者・選択の役割を小さな例で確かめます。 -/
namespace TextII.World23Supplement
set_option autoImplicit false

-- 第10問の二つの操作を同じ集合族で比べます。
-- ここでは内側の二つの集合を ∅ と {0} で表します。
def family : Set (Set ℕ) := {∅, {0}}

theorem familyInPower : family ∈ Set.powerset family := by
  intro x hx
  exact hx

theorem unionFamily : ⋃₀ family = ({0} : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨B, hB, hx⟩
    rcases Set.mem_insert_iff.mp hB with h | h
    · rw [h] at hx
      exact False.elim hx
    · rw [Set.mem_singleton_iff.mp h] at hx
      exact hx
  · intro hx
    exact ⟨{0}, Or.inr rfl, hx⟩

-- 第23問の後者の計算を 0, 1, 2, 3 の所属表で確かめます。
-- 小さい自然数による表示を用い、すべての集合を自然数と同一視しません。
def below (a b : ℕ) : Prop := a < b

theorem zeroEmpty : TextII.EmptySpec below 0 := by
  intro x
  exact Nat.not_lt_zero x

theorem nextIsSuccessor (n : ℕ) : TextII.SuccessorSpec below n (n + 1) := by
  intro y
  change y < n + 1 ↔ y < n ∨ y = n
  exact Nat.lt_succ_iff.trans Nat.le_iff_lt_or_eq

example : below 2 3 := TextII.successorSelfMem below 2 3 (nextIsSuccessor 2)
example : ¬ below 3 3 := Nat.lt_irrefl 3

-- 第24問では、無限公理の仮定から取り出す情報を範囲に限定します。
theorem emptyByRange {U : Type*} (E : U → U → Prop)
    (hInf : TextII.InfinityAxiom E)
    (hSep : TextII.SeparationFor E (fun x => x ≠ x)) :
    ∃ e, TextII.EmptySpec E e := by
  rcases hInf with ⟨domain, -⟩
  exact TextII.emptyExistsFromSeparation E domain hSep

-- 第33問の模範解答と、非空性の証明を一度分解する別解を比べます。
theorem constantByChoice {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h

theorem constantByCases {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  rcases h with ⟨b⟩
  refine ⟨?_⟩
  intro a
  exact b

-- 第34問では添字 i ごとに型 B i が違うので、各型から一斉に選びます。
theorem chooseAllDirect {ι : Type*} (B : ι → Type*)
    (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  exact ⟨fun i => Classical.choice (h i)⟩

-- 第35問の別解。毎回、二番目の候補を選びます。
theorem explicitNext : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨Nat.succ, ?_⟩
  intro n
  exact Or.inr rfl

-- 第14・15問の分出で使う条件を型付き集合で確かめます。
example {α : Type*} (A B : Set α) : A ∩ B = {x | x ∈ A ∧ x ∈ B} := by
  rfl
example {α : Type*} (A B : Set α) : A \ B = {x | x ∈ A ∧ x ∉ B} := by
  rfl

-- 仮定としての公理と Lean の公理依存性は異なる。
#print axioms familyInPower
#print axioms unionFamily
#print axioms zeroEmpty
#print axioms nextIsSuccessor
#print axioms emptyByRange
#print axioms constantByChoice
#print axioms constantByCases
#print axioms chooseAllDirect
#print axioms explicitNext
#print axioms TextII.emptyUnique
#print axioms TextII.emptyExistsUnique
#print axioms TextII.noSelfMembership
#print axioms TextII.noTwoCycle
#print axioms TextII.noDescendingWithRange
#print axioms TextII.chooseAll
#print axioms TextII.explicitChoice

end TextII.World23Supplement

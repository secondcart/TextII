import Game.Topics.NaturalConstruction

/-! 第25回の補足。紙の課題を Lean で検算し、抽象的な所属と Lean の自然数を比較します。 -/
namespace TextII.World25Supplement
set_option autoImplicit false

/-! 第7問。自然数を、自分より小さい自然数の集合として読みます。 -/

def below (n : ℕ) : Set ℕ := {m | TextII.natMem m n}

example (m n : ℕ) : m ∈ below n ↔ m < n := by rfl

theorem belowSubset (m n : ℕ) : below m ⊆ below n ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hmn
    have hn : n ∈ below m := by
      change n < m
      omega
    have hlt : n < n := h hn
    omega
  · intro h x hx
    change x < m at hx
    change x < n
    omega

example (m n : ℕ) (h : m ∈ below n) : below m ⊆ below n := by
  apply (belowSubset m n).mpr
  change m < n at h
  omega

/-! 第20問。二つの帰納的集合から始めて、ω の元を両方向の包含で特定します。 -/

def step (n : ℤ) := n + 1
def fromMinusThree : Set ℤ := {n | -3 ≤ n}
def nonnegative : Set ℤ := {n | 0 ≤ n}

theorem fromMinusThreeInductive : TextII.IsInductiveSet 0 step fromMinusThree := by
  constructor
  · change (-3 : ℤ) ≤ 0
    omega
  · intro n hn
    change -3 ≤ n at hn
    change -3 ≤ n + 1
    omega

theorem nonnegativeInductive : TextII.IsInductiveSet 0 step nonnegative := by
  constructor
  · exact le_refl (0 : ℤ)
  · intro n hn
    change 0 ≤ n at hn
    change 0 ≤ n + 1
    omega

theorem omegaInteger (I : Set ℤ) (hI : TextII.IsInductiveSet 0 step I) :
    TextII.omegaOf 0 step I = nonnegative := by
  apply Set.Subset.antisymm
  · exact TextII.omegaSubsetAny 0 step I nonnegative hI nonnegativeInductive
  · have allNat : ∀ k : ℕ, (k : ℤ) ∈ TextII.omegaOf 0 step I := by
      intro k
      induction k with
      | zero => exact TextII.omegaZero 0 step I
      | succ k ih =>
        rw [Nat.cast_succ]
        exact TextII.omegaSucc 0 step I (k : ℤ) ih
    intro n hn
    change 0 ≤ n at hn
    have hx := allNat n.toNat
    rw [Int.toNat_of_nonneg hn] at hx
    exact hx

example : TextII.omegaOf 0 step Set.univ = TextII.omegaOf 0 step fromMinusThree := by
  apply TextII.omegaIndependent
  · constructor
    · exact Set.mem_univ _
    · intro n _
      exact Set.mem_univ _
  · exact fromMinusThreeInductive

example : TextII.omegaOf 0 step fromMinusThree = nonnegative :=
  omegaInteger _ fromMinusThreeInductive

/-! 第37・38問。通常の Lean では後者の基本定理も使えます。
ゲームの第38問では循環を順序から排除し、同じ結論を第35問から導きます。 -/

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact Nat.succ_ne_zero n

example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact Nat.succ.inj h

theorem noNatCycle : ∀ x y : ℕ, ¬ (TextII.natMem x y ∧ TextII.natMem y x) := by
  intro x y hxy
  change x < y ∧ y < x at hxy
  omega

example : Function.Injective Nat.succ :=
  TextII.setSuccInjective TextII.natMem Nat.succ TextII.natSuccessor noNatCycle

/-! 第44問。第二引数に従う再帰の規則から、第一引数が 0 の場合を導きます。 -/

example : TextII.addRec 3 2 = 5 := by
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

theorem zeroLeft (k : ℕ) : TextII.addRec 0 k = k := by
  induction k with
  | zero => exact TextII.addRecZero 0
  | succ k ih => rw [TextII.addRecSucc, ih]

example (n k : ℕ) : TextII.addRec n k = n + k := by
  induction k with
  | zero => exact TextII.addRecEqZero n
  | succ k ih => exact TextII.addRecEqStep n k ih

#check Nat.rec
#check MyNat.rec
#eval TextII.addRec 3 2
#eval TextII.addRec 4 0
#eval TextII.addRec 2 5
#print axioms TextII.omegaInduction
#print axioms TextII.omegaMembers
#print axioms TextII.positiveInductionSet
#print axioms TextII.setSuccInjective
#print axioms TextII.succInjectiveOfFoundation
#print axioms TextII.addRecEq
#print axioms zeroLeft

end TextII.World25Supplement

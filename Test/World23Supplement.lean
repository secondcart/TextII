import Game.Topics.ZFCAxioms

/-! 講座の補助教材。ゲームとは異なりネストされた証明も使える。 -/
namespace TextII.World23Supplement
set_option autoImplicit false

-- 講座と同じ、Lean 自身の選択原理を直接使用する形。
theorem chooseAllDirect {ι : Type*} (B : ι → Type*)
    (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  exact ⟨fun i => Classical.choice (h i)⟩

-- 演習23.1(2)：通常の Lean の集合の定義との対応。
example {α : Type*} (A B : Set α) : A ∩ B = {x | x ∈ A ∧ x ∈ B} := by
  rfl
example {α : Type*} (A B : Set α) : A \ B = {x | x ∈ A ∧ x ∉ B} := by
  rfl

-- 仮定としての公理と Lean の公理依存性は異なる。
#print axioms TextII.emptyUnique
#print axioms TextII.emptyExistsUnique
#print axioms TextII.noSelfMembership
#print axioms TextII.noTwoCycle
#print axioms TextII.noDescendingWithRange
#print axioms TextII.chooseAll
#print axioms TextII.explicitChoice

end TextII.World23Supplement

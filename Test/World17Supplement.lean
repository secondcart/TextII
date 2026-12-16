import Game.Topics.FiniteInfinite

/-! 第17回：通常の Lean での帰納法と列挙データ。 -/
set_option autoImplicit false

namespace TextII.World17Supplement

def finExample : Fin 5 := ⟨3, by decide⟩
#eval finExample.val

noncomputable def finiteSize (α : Type*) [Finite α] : ℕ := by
  letI : Fintype α := Fintype.ofFinite α
  exact Fintype.card α

-- n を導入する前に m について帰納法を行う。
theorem finEquivSizeInduction (m : ℕ) :
    ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  induction m with
  | zero =>
    exact TextII.finSizeZero
  | succ m ih =>
    exact TextII.finSizeStep m ih

-- 数え上げの理論が確立された後の短い別解。
example (m n : ℕ) (e : Fin m ≃ Fin n) : m = n := by
  have h := Fintype.card_congr e
  simpa only [Fintype.card_fin] using h

-- 有限型の自己単射が全射となることを Mathlib の定理で示す別解。
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) :
    Function.Surjective f := by
  exact Finite.surjective_of_injective hf

#print axioms TextII.finEquivSize
#print axioms TextII.dedekindInfinite
#print axioms TextII.posNatInfinite
end TextII.World17Supplement

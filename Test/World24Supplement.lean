import Game.Topics.ChoiceAxiom
import Mathlib.RingTheory.Ideal.Maximal

/-! 第24回の紙の課題を、通常の Lean で確かめます。 -/
namespace TextII.World24Supplement
set_option autoImplicit false
open Set

theorem finiteChoiceInduction {α : Type*} (n : ℕ) :
    ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) →
      ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  induction n with
  | zero => exact TextII.finiteChoiceZero
  | succ n ih => exact TextII.finiteChoiceStep n ih

-- 第22問。第19回の番号を、符号を反転してから読みます。
def zig (z : ℤ) : ℕ := TextII.intRank (-z)

example : [zig 0, zig (-1), zig 1, zig (-2), zig 2, zig (-3), zig 3] =
    [0, 1, 2, 3, 4, 5, 6] := by
  decide

theorem zigInjective : Function.Injective zig := by
  intro a b h
  have he : -a = -b := TextII.intRankInj h
  exact neg_inj.mp he

-- 最小の番号を持つ元を一つ取り、その元が最小だと確認します。
theorem zigHasLeast : TextII.HasLeastMembers (fun a b : ℤ => zig a ≤ zig b) := by
  intro S hS
  have h : (zig '' S).Nonempty := hS.image zig
  rcases TextII.natHasLeast _ h with ⟨m, ⟨a, ha, rfl⟩, hmin⟩
  refine ⟨a, ha, ?_⟩
  intro x hx
  exact hmin _ ⟨x, hx, rfl⟩

-- 第32問。値を返す関数を定義する前に、グラフの各行の一意存在を証明します。
theorem uniqueLeastGraph {ι α : Type*} (r : α → α → Prop)
    (hw : TextII.HasLeastMembers r) (hanti : TextII.RelAntisymm r)
    (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) :
    ∃! m, m ∈ A i ∧ ∀ x ∈ A i, r m x := by
  rcases hw (A i) (hA i) with ⟨m, hm, hmin⟩
  refine ⟨m, ⟨hm, hmin⟩, ?_⟩
  intro x hx
  exact TextII.choiceLeastUnique r hanti (A i) x m hx.1 hm hx.2 hmin

-- 第40問。異なる反例でも加法の閉性が破れます。
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h4 : (4 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨2, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h7 := h.2.1 4 3 h4 h3
  change (2 : ℤ) ∣ (4 + 3) ∨ (3 : ℤ) ∣ (4 + 3) at h7
  norm_num at h7

-- 第42問の課題。第28問は、鎖を調べずに第26問からも従います。
theorem properThreeDirect :
    ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  exact TextII.finiteChainMaximal TextII.properThree ⟨∅, TextII.properThreeEmpty⟩

-- Mathlib のイデアルを使って極大イデアルの存在を示す別解。
example (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal R, I.IsMaximal := by
  exact Ideal.exists_maximal R

-- 出力には、ライブラリの補題を通じた間接的な依存も含まれます。
#print axioms finiteChoiceInduction
#print axioms TextII.finiteChoice
#print axioms TextII.natHasLeast
#print axioms TextII.chooseFromValid
#print axioms TextII.countableChoice
#print axioms TextII.adjacentChoice
#print axioms TextII.leastChoiceValid
#print axioms TextII.choiceLeastUnique
#print axioms uniqueLeastGraph
#print axioms properThreeDirect
#print axioms TextII.properThreeMaximal
#print axioms TextII.maximalProperIdeal

end TextII.World24Supplement

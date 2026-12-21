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

-- 第16問の紙の課題。使われた巣にだけ番号を振ります。
-- 紙では三つの巣を順に調べます。ここでは第24問の番号付けも利用します。
theorem fourBirdsThreeNests (f : Fin 4 → Fin 3) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  by_contra hn
  have hf : Function.Injective f := by
    intro a b h
    by_contra hne
    exact hn ⟨a, b, hne, h⟩
  rcases TextII.finSubsetNumbering 3 (Set.range f) with ⟨m, ⟨u⟩, hle, _⟩
  rcases TextII.toRangeEquiv f hf with ⟨v⟩
  have h := TextII.finEquivSize 4 m (v.trans u.symm)
  omega

-- 第33問はほかの元を選んでも解けます。
example : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  intro h
  rcases h with ⟨n, hn⟩
  change 3 = 2 * n.val at hn
  omega

-- 第36問の紙の課題。行き先を正の番号だけに絞り、逆写像も式で指定します。
def occupied : Set ℕ := {n | 0 < n}

def moveGuests : ℕ ≃ occupied where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun y := y.val - 1
  left_inv := by
    intro n
    change n + 1 - 1 = n
    omega
  right_inv := by
    intro y
    apply Subtype.ext
    have hy : 0 < y.val := y.property
    change y.val - 1 + 1 = y.val
    omega

theorem roomZeroFree : occupied ≠ Set.univ := by
  intro h
  have h0 : 0 ∈ occupied := by rw [h]; exact Set.mem_univ 0
  exact (Nat.lt_irrefl 0) h0

example : Infinite ℕ := TextII.dedekindInfinite occupied roomZeroFree moveGuests

-- 第45問の紙の課題。全射の右逆写像を第42問に渡します。
theorem finiteSelfInjective {α : Type*} [Finite α] (f : α → α)
    (hs : Function.Surjective f) : Function.Injective f := by
  let g := TextII.inverseOfSurj f hs
  have hfg : Function.LeftInverse f g := TextII.inverseRight f hs
  have hgs := TextII.finiteSelfSurjective g (TextII.injectiveOfLeft hfg)
  have hgf : Function.LeftInverse g f := by
    intro x
    rcases hgs x with ⟨y, rfl⟩
    rw [hfg y]
  exact TextII.injectiveOfLeft hgf

def previousRoom (n : ℕ) : ℕ := n - 1

theorem previousRoomSurjective : Function.Surjective previousRoom := by
  intro y
  refine ⟨y + 1, ?_⟩
  unfold previousRoom
  omega

theorem previousRoomNotInjective : ¬ Function.Injective previousRoom := by
  intro hi
  have h : (0 : ℕ) = 1 := hi (show previousRoom 0 = previousRoom 1 from rfl)
  omega

-- ここに出るのは、この実装が参照した定義・補題まで含めた公理です。
-- 数学上その公理なしでは証明できない、という主張ではありません。
#print axioms Fintype.ofFinite
#print axioms Fintype.equivFin
#print axioms TextII.removePair
#print axioms finSuccAboveEquiv
#print axioms TextII.smallerFinEquiv
#print axioms TextII.finEquivSize
#print axioms TextII.finSubsetNumbering
#print axioms TextII.noEquivProper
#print axioms TextII.doubleToEvensBijective
#print axioms Infinite.of_injective_to_set
#print axioms TextII.dedekindInfinite
#print axioms Equiv.ofBijective
#print axioms TextII.posNatInfinite
#print axioms TextII.toRangeEquiv
#print axioms TextII.finiteSelfSurjective
#print axioms TextII.succNotSurjective
#print axioms moveGuests
#print axioms finiteSelfInjective

end TextII.World17Supplement

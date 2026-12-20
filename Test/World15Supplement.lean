import Game.Topics.ImagesPreimages

open Set

namespace TextII.World15Supplement

-- 逆像に関する公式は定義上成立する。ゲームではあえて外延性で証明した。
example {α β : Type*} (f : α → β) (C D : Set β) :
    f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by rfl
example {α β : Type*} (f : α → β) (C D : Set β) :
    f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by rfl
example {α β : Type*} (f : α → β) (C : Set β) :
    f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by rfl

-- 単射性と、任意の集合が像の逆像と一致することの同値を示す。
example {α β : Type*} (f : α → β) :
    Function.Injective f ↔ ∀ S : Set α, f ⁻¹' (f '' S) = S := by
  constructor
  · intro hf S
    exact TextII.preimageImageOfInjective f hf S
  · intro h
    exact TextII.injectiveOfPreimageImage f h

-- 第17問の紙の課題です。平方が 4 になる入力を因数分解で求めます。
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold TextII.squareMap
  constructor
  · intro h
    have h0 : (x + 2) * (x - 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with hl | hr
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  ext x
  constructor
  · intro hx
    have h : x ^ 2 ≤ -1 := hx.2
    nlinarith [sq_nonneg x]
  · intro hx
    exact False.elim hx

-- 第24問。二つの入力を同じ出力に送る定値写像で比べます。
private def constantMap (_ : Bool) : Unit := ()

example : constantMap '' (({false} : Set Bool) ∩ {true}) ≠
    (constantMap '' {false}) ∩ (constantMap '' {true}) := by
  intro he
  have h : () ∈ (constantMap '' {false}) ∩ (constantMap '' {true}) :=
    ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
  rw [← he] at h
  rcases h with ⟨b, hb, _⟩
  have h1 : b = false := hb.1
  have h2 : b = true := hb.2
  cases h1.symm.trans h2

-- 第31問。単射の場合と同様に、逆向きは一点集合だけで確かめられます。
example {α β : Type*} (f : α → β) :
    Function.Surjective f ↔ ∀ T : Set β, f '' (f ⁻¹' T) = T := by
  constructor
  · intro hf T
    exact TextII.imagePreimageOfSurjective f hf T
  · intro h y
    have hy : y ∈ ({y} : Set β) := rfl
    rw [← h {y}] at hy
    rcases hy with ⟨x, _, he⟩
    exact ⟨x, he⟩

-- 第37問。整数を二倍する写像で、往復した集合を二通りに求めます。
private theorem doublePreimage :
    TextII.doubleInt ⁻¹' ({1, 2, 3, 4} : Set ℤ) = {1, 2} := by
  ext n
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.doubleInt]
  omega

private theorem doubleRoundTrip :
    TextII.doubleInt '' (TextII.doubleInt ⁻¹' ({1, 2, 3, 4} : Set ℤ)) = {2, 4} := by
  rw [doublePreimage, Set.image_insert_eq, Set.image_singleton]
  rfl

example : ({1, 2, 3, 4} : Set ℤ) ∩ Set.range TextII.doubleInt = {2, 4} := by
  rw [← TextII.imagePreimageEqInterRange]
  exact doubleRoundTrip

end TextII.World15Supplement

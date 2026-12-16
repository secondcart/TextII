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

end TextII.World15Supplement

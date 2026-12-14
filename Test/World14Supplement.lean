import Game.Topics.Bijections
import Mathlib.Logic.Equiv.Defs

namespace TextII.World14Supplement

-- 講座の calc を使う別証明。
example {α β : Type*} {f : α → β} {g : β → α}
    (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  calc
    a = g (f a) := (hl a).symm
    _ = g (f b) := congrArg g hab
    _ = b := hl b

example {α β : Type*} (f : α → β) (g h : β → α)
    (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  calc
    g = g ∘ id := by rfl
    _ = g ∘ (f ∘ h) := by rw [hh]
    _ = (g ∘ f) ∘ h := by rfl
    _ = id ∘ h := by rw [hg]
    _ = h := by rfl

-- Equiv は写像・逆写像・両側の証明をまとめた構造。
noncomputable def affineEquiv : ℝ ≃ ℝ where
  toFun := TextII.affine
  invFun := TextII.affineInv
  left_inv := TextII.leftFromComp TextII.affineLeft
  right_inv := TextII.rightFromComp TextII.affineRight

-- 非負実数上の平方根を具体的な逆写像として確認する。
noncomputable def sqrtOnNonneg (y : TextII.NonnegReal) : TextII.NonnegReal :=
  ⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩

example : sqrtOnNonneg ∘ TextII.squareOnNonneg = id := by
  funext x
  apply Subtype.ext
  change Real.sqrt (x.val ^ 2) = x.val
  exact Real.sqrt_sq x.property

example : TextII.squareOnNonneg ∘ sqrtOnNonneg = id := by
  funext y
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property

end TextII.World14Supplement

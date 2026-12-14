import Game.Topics.Maps

-- 通常のLeanで実行する補足。型の違い・定義上の等号・写像の値の計算。
#check TextII.squareMap
#check TextII.squareToNonneg
#check TextII.restrictTo
#check TextII.shiftedRestricted
#eval TextII.alternating 0
#eval TextII.alternating 1
#eval TextII.alternating 2
#eval TextII.triple 1

example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  rfl

example {α β : Type*} (f : α → β) : id ∘ f = f := by
  rfl

example {α β : Type*} (f : α → β) : f ∘ id = f := by
  rfl

example : Set.range TextII.shiftedSquare = Set.range TextII.shiftedRestricted := by
  rw [TextII.shiftedRange, TextII.shiftedRestrictedRange]

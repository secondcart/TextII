import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 19
Title "共通部分の逆像"

Introduction "
共通部分に入るかどうかを、x を写した先で調べます。`f x` が C と D の両方に入るという条件を、二つの逆像を使って書き直してください。
"

/-- 共通部分の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同じ命題の同値なので成立します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x が共通部分の逆像に入るのは、f(x) が C にも D にも入るときである。これは x が C の逆像にも D の逆像にも入ることと同値なので、両辺の集合は等しい。
"

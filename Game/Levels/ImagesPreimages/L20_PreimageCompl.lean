import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 20
Title "補集合の逆像"

Introduction "
逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。
"

/-- 補集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同じ命題の同値です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x が補集合の逆像に属することは f(x) が元の集合に属さないことです。これは x がその逆像に属さないことと同値です。補集合を取る操作と逆像を取る操作を交換できます。
"

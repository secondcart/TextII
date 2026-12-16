import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 21
Title "補足：差集合の逆像"

Introduction "
逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

差集合についても逆像は等号を保ちます。
"

/-- 補足：差集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "両辺は同じ命題です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
出力が差集合に入るとは、一方に属し、他方には属さないことです。同じ入力でこの二条件を判定できるので、逆像は差集合を保ちます。
"

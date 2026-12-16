import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 18
Title "和集合の逆像"

Introduction "
逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

逆像では入力が最初から固定されています。単射性も全射性も仮定しません。
"

/-- 和集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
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
x が和集合の逆像に入るとは、f(x) が二集合の少なくとも一方に入ることです。これは x が一方の逆像に入ることと同値です。任意の x で所属条件が一致します。
"

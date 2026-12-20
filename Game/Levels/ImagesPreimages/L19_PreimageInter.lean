import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 19
Title "共通部分の逆像"

Introduction "
第18問の「少なくとも一方」を「両方」に替えます。二つの条件を確かめるとき、同じ入力 x について調べる出力はいくつあるでしょうか。
"

/-- 共通部分の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "同じ出力についての「かつ」が両辺に現れます。定義を開けば一致する場合の手を使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x が共通部分の逆像に入るのは、`f x` が C にも D にも入るときです。これは x が二つの逆像の両方に入ることと同値です。同じ出力についての連言を読むだけで、排中律は使いません。
"

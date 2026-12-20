import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 18
Title "和集合の逆像"

Introduction "
ここからは一般の写像を考えます。C と D を合わせてから逆像を取る場合と、別々に逆像を取ってから合わせる場合で、入力 x の所属条件を読み比べてください。
"

/-- 和集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "二つの所属条件を「または」で結んだ式が、両側で一致しますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x が和集合の逆像に入る条件は、`f x` が C と D の少なくとも一方に入ることです。これは x がどちらかの逆像に入るという条件と一致します。選言をそのまま読み替えるので排中律は不要です。
"

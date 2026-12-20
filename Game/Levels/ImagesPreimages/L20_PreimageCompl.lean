import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 20
Title "補集合の逆像"

Introduction "
終域で C に入らない値を指定することと、定義域で C の逆像から外れることを比べます。左右の補集合はそれぞれ何を全体集合として取っていますか。
"

/-- 補集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "両辺とも出力の所属を否定する形です。定義だけで同じ命題になりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x が補集合の逆像に入る条件は `f x ∉ C` です。これは x が C の逆像に入らないことと同じです。否定をそのまま使うので、所属するかどうかを排中律で場合分けする必要はありません。
"

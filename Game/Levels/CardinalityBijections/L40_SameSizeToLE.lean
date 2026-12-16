import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 40
Title "濃度の一致なら二方向の単射が存在する"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

全単射自身と逆写像はいずれも単射です。
"

/-- 濃度の一致なら二方向の単射が存在する。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint (strict := true) "全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "二方向の単射の存在を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `TextII.SizeLE {α} {β}` です。{e} の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj {e} {e}.injective`"
  exact TextII.sizeLEOfInj e e.injective
  Hint (strict := true) "逆写像の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj {e}.symm {e}.symm.injective`"
  exact TextII.sizeLEOfInj e.symm e.symm.injective

NewTheorem TextII.sizeLEAntisymm

Conclusion "
### 証明を振り返る
一つの全単射から、それ自身と逆写像という二つの単射を取り出せます。よって等濃なら双方向の大小関係が成立します。
"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 40
Title "濃度の一致なら二方向の単射が存在する"

Introduction "
第39問の逆を考えます。逆写像付きの対応が一つあれば、向きの違う二つの単射をどう取り出せますか。
"

/-- 濃度の一致なら二方向の単射が存在する。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "二方向の単射の存在を別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "目標は `TextII.SizeLE {α} {β}` です。{e} の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj {e} {e}.injective`"
  exact TextII.sizeLEOfInj e e.injective
  Hint "逆写像の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj {e}.symm {e}.symm.injective`"
  exact TextII.sizeLEOfInj e.symm e.symm.injective

NewTheorem TextII.sizeLEAntisymm

Conclusion "
### 証明を振り返る
全単射 e と逆写像 `e.symm` はどちらも単射です。それぞれの単射性から一方向ずつ濃度の大小が得られます。逆写像がすでに与えられているので、新たに原像を選ぶ必要はありません。
"

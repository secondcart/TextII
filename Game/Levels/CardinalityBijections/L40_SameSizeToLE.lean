import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 40
Title "濃度の一致なら二方向の単射が存在する"

Introduction "全単射自身と逆写像はいずれも単射です。"

/-- 濃度の一致なら二方向の単射が存在する。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "全単射を取り出します。"
  rcases h with ⟨e⟩
  Hint "二方向の単射の存在を別々に示します。"
  constructor
  Hint "e の単射性を利用します。"
  exact TextII.sizeLEOfInj e e.injective
  Hint "逆写像の単射性を利用します。"
  exact TextII.sizeLEOfInj e.symm e.symm.injective

NewTheorem TextII.sizeLEAntisymm

Conclusion "ここで証明した内容を次の問題でも利用します。"

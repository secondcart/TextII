import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 6
Title "有限型：要素数の一致から濃度の一致"

Introduction "同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。"

/-- 有限型：要素数の一致から濃度の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  Hint "α を番号に対応させ、番号から β への全単射を構成します。"
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  Hint "番号の個数を β の要素数に書き換えます。"
  rw [h]
  Hint "β の番号付けの逆写像を選びます。"
  exact (Fintype.equivFin β).symm

NewTheorem TextII.sameSizeTrans

Conclusion "ここで証明した内容を次の問題でも利用します。"

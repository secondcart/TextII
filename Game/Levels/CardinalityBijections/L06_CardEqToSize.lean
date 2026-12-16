import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 6
Title "有限型：要素数の一致から濃度の一致"

Introduction "
同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。
"

/-- 有限型：要素数の一致から濃度の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  Hint (strict := true) "{α} を番号に対応させ、番号から {β} への全単射を構成します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(Fintype.equivFin {α}).trans ?_⟩`"
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  Hint (strict := true) "番号の個数を {β} の要素数に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}]`"
  rw [h]
  Hint (strict := true) "{β} の番号付けの逆写像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (Fintype.equivFin {β}).symm`"
  exact (Fintype.equivFin β).symm

NewTheorem TextII.sameSizeTrans

Conclusion "
### 証明を振り返る
要素数が等しい二つの有限型には、同じ個数の番号を振れます。同じ番号の元同士を対応させると全単射になります。
"

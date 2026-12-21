import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 6
Title "有限型：要素数の一致から濃度の一致"

Introduction "
二つの有限型に同じ個数の番号を振ったとき、同じ番号の元どうしを結べますか。第17回の `Fintype.equivFin` で元を番号に移す向きを確かめましょう。
"

/-- 有限型：要素数の一致から濃度の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  Hint "{α} を番号に対応させ、番号から {β} への全単射を構成します。"
  Hint (hidden := true) "入力例　`refine ⟨(Fintype.equivFin {α}).trans ?_⟩`"
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  Hint "番号の個数を {β} の要素数に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}]`"
  rw [h]
  Hint "{β} の番号付けの逆写像を選びます。"
  Hint (hidden := true) "入力例　`exact (Fintype.equivFin {β}).symm`"
  exact (Fintype.equivFin β).symm

NewTheorem TextII.sameSizeTrans

Conclusion "
### 証明を振り返る
α の元を番号に変え、要素数の等式で番号の範囲をそろえ、その番号に対応する β の元に送ります。`Fintype.equivFin` は古典的選択を使って番号付けを一つ選びます。
"

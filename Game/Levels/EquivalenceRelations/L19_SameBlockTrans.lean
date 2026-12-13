import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 19
Title "分割から作る関係：推移性"

Introduction "a,b が S に属し、b,c が T に属すると仮定します。b が共通の元なので分割の第二条件から S=T となります。"

/-- 分割から作る関係：推移性。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  Hint "三つの元と二つの関係を仮定します。"
  intro a b c hab hbc
  Hint "a,b を含むブロック S を取り出します。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "b,c を含むブロック T を取り出します。"
  rcases hbc with ⟨T, hT, hbT, hc⟩
  Hint "b は双方に属するので分割の第二条件から S=T を得ます。"
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  Hint "c の所属先を T から S へ書き換えます。"
  rw [← hST] at hc
  Hint "a と c が S に属することを示します。"
  exact ⟨S, hS, ha, hc⟩


Conclusion "共通の元が二つのブロックを結び付けました。"

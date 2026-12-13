import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 17
Title "分割から作る関係：反射性"

Introduction "sameBlock P a b は a と b が同じブロックに属することです。全体を覆う条件から a を含むブロックを選べます。"

/-- 分割から作る関係：反射性。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  Hint "任意の元 a を取ります。"
  intro a
  Hint "全体を覆う条件から a を含むブロック S を取り出します。"
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  Hint "a と a が同じブロックに属することを示します。"
  exact ⟨S, hS, ha, ha⟩

NewDefinition TextII.sameBlock

NewTheorem TextII.classesPartition

Conclusion "分割から作った関係は反射的です。"

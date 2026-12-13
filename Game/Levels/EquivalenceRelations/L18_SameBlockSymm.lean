import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 18
Title "分割から作る関係：対称性"

Introduction "同じブロックに属するという関係は、分割の条件がなくても対称的です。"

/-- 分割から作る関係：対称性。表示された命題を証明してください。 -/
Statement {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  Hint "a と b が同じブロックに属すると仮定します。"
  intro a b hab
  Hint "共通のブロックと二つの所属を取り出します。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "同じブロックで所属の順序を逆にします。"
  exact ⟨S, hS, hb, ha⟩


Conclusion "対称性の証明では所属の順序を入れ替えるだけです。"

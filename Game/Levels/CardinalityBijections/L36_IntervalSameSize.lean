import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 36
Title "半開区間と閉区間の濃度は等しい"

Introduction "
二方向の単射を構成したのでこの性質を適用できます。真部分集合でも濃度が等しいことがあります。
"

/-- 半開区間と閉区間の濃度は等しい。 -/
Statement : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  Hint (strict := true) "二方向の単射から全単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩`"
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  Hint (strict := true) "Equiv を作って濃度の一致を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective {h} {hh}⟩`"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.closedToHalfInj

Conclusion "
### 証明を振り返る
一方向には包含、逆方向には半分にする写像が使えます。互いに逆でなくても、二つの単射から Schröder–Bernstein の定理で全単射の存在が従います。
"

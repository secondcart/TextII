import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 36
Title "半開区間と閉区間の濃度は等しい"

Introduction "二方向の単射を構成したので定理18.3を適用できます。真部分集合でも濃度が等しいことがあります。"

/-- 半開区間と閉区間の濃度は等しい。 -/
Statement : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  Hint "二方向の単射から全単射を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩`。変数名は画面に合わせてください。"
  rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  Hint "Equiv を作って濃度の一致を示します。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective h hh⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.closedToHalfInj

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 二方向の単射から全単射を得ます。 Lean：`rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩`\n2. 得られた証明を現在の結論に適用する。 Equiv を作って濃度の一致を示します。 Lean：`exact ⟨Equiv.ofBijective h hh⟩`"

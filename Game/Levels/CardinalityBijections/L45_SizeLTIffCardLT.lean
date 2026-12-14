import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 45
Title "有限型：濃度の狭義不等式"

Introduction "濃度が真に小さいとは以下であり、同じ濃度ではないことです。"

/-- 有限型：濃度の狭義不等式。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  Hint "狭義不等式の定義を展開します。"
  unfold TextII.SizeLT
  Hint "二つの述語を自然数の比較に変換します。"
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  Hint "自然数の大小関係から同値を示します。"
  omega

NewTheorem TextII.sizeLEIffCardLE

Conclusion "ここで証明した内容を次の問題でも利用します。"

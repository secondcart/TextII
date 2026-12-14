import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 41
Title "濃度の一致と二方向の大小"

Introduction "Schröder–Bernsteinの定理と逆方向を組み合わせます。"

/-- 濃度の一致と二方向の大小。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "濃度の一致から二方向の単射を得る定理を利用します。"
  exact TextII.sameSizeToLE
  Hint "二方向の大小を仮定します。"
  intro h
  Hint "定理18.3の帰結を利用します。"
  exact TextII.sizeLEAntisymm h.1 h.2

NewTheorem TextII.sameSizeToLE

Conclusion "ここで証明した内容を次の問題でも利用します。"

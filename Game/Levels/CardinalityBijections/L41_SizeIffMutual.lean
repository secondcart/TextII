import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 41
Title "濃度の一致と二方向の大小"

Introduction "
第39・40問を合わせると、「同じ濃度」を単射だけでどう言い換えられますか。どちらの向きが Schröder–Bernstein の定理を使うか確かめましょう。
"

/-- 濃度の一致と二方向の大小。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "濃度の一致から二方向の単射を得る定理を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.sameSizeToLE`"
  exact TextII.sameSizeToLE
  Hint "二方向の大小を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "第39問で、二つの向きの比較から何を導けましたか。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEAntisymm {h}.1 {h}.2`"
  exact TextII.sizeLEAntisymm h.1 h.2

NewTheorem TextII.sameSizeToLE

Conclusion "
### 証明を振り返る
順方向は全単射とその逆写像を使います。逆方向は二つの単射から全単射を作る第39問です。以後は `TextII.sizeIffMutual` で二つの見方を行き来できます。
"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 41
Title "濃度の一致と二方向の大小"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

Schröder–Bernsteinの定理と逆方向を組み合わせます。
"

/-- 濃度の一致と二方向の大小。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "濃度の一致から二方向の単射を得る定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sameSizeToLE`"
  exact TextII.sameSizeToLE
  Hint (strict := true) "二方向の大小を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "この性質の帰結を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEAntisymm {h}.1 {h}.2`"
  exact TextII.sizeLEAntisymm h.1 h.2

NewTheorem TextII.sameSizeToLE

Conclusion "
### 証明を振り返る
等濃から双方向の単射を得るには全単射と逆写像を使います。双方向の単射から等濃に戻る向きが Schröder–Bernstein の定理です。
"

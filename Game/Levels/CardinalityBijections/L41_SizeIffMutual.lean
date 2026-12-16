import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 41
Title "濃度の一致と二方向の大小"

Introduction "Schröder–Bernsteinの定理と逆方向を組み合わせます。"

/-- 濃度の一致と二方向の大小。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "濃度の一致から二方向の単射を得る定理を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sameSizeToLE`。変数名は画面に合わせてください。"
  exact TextII.sameSizeToLE
  Hint "二方向の大小を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "定理18.3の帰結を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEAntisymm h.1 h.2`。変数名は画面に合わせてください。"
  exact TextII.sizeLEAntisymm h.1 h.2

NewTheorem TextII.sameSizeToLE

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 濃度の一致から二方向の単射を得る定理を利用します。 Lean：`exact TextII.sameSizeToLE`\n3. 仮定を置くか、任意の対象を固定する。 二方向の大小を仮定します。 Lean：`intro h`\n4. 得られた証明を現在の結論に適用する。 定理18.3の帰結を利用します。 Lean：`exact TextII.sizeLEAntisymm h.1 h.2`"

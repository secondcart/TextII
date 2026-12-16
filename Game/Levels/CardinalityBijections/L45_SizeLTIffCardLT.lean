import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 45
Title "有限型：濃度の狭義不等式"

Introduction "濃度が真に小さいとは以下であり、同じ濃度ではないことです。"

/-- 有限型：濃度の狭義不等式。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  Hint "狭義不等式の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.SizeLT`。変数名は画面に合わせてください。"
  unfold TextII.SizeLT
  Hint "二つの述語を自然数の比較に変換します。"
  Hint (hidden := true) "入力例：`rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]`。変数名は画面に合わせてください。"
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  Hint "自然数の大小関係から同値を示します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.sizeLEIffCardLE

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 狭義不等式の定義を展開します。 Lean：`unfold TextII.SizeLT`\n2. 等式または同値を用いて書き換える。 二つの述語を自然数の比較に変換します。 Lean：`rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]`\n3. 整数・自然数の線形算術を確認する。 自然数の大小関係から同値を示します。 Lean：`omega`"

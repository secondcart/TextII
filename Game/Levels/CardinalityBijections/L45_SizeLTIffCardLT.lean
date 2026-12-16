import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 45
Title "有限型：濃度の狭義不等式"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

濃度が真に小さいとは以下であり、同じ濃度ではないことです。
"

/-- 有限型：濃度の狭義不等式。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  Hint (strict := true) "狭義不等式の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.SizeLT`"
  unfold TextII.SizeLT
  Hint (strict := true) "二つの述語を自然数の比較に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]`"
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  Hint (strict := true) "自然数の大小関係から同値を示します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.sizeLEIffCardLE

Conclusion "
### 証明を振り返る
有限型では、単射が存在し全単射は存在しないという条件は、要素数が以下で、しかも等しくないという条件に一致します。
"

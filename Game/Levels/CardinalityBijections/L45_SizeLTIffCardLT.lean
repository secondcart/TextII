import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 45
Title "有限型：濃度の狭義不等式"

Introduction "
第44問の「以下」を「より小さい」に変えるには、どの場合を除外すればよいでしょうか。第7問の等号の判定も使います。
"

/-- 有限型：濃度の狭義不等式。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  Hint "狭義不等式の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.SizeLT`"
  unfold TextII.SizeLT
  Hint "二つの述語を自然数の比較に変換します。"
  Hint (hidden := true) "入力例　`rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]`"
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  Hint "自然数の大小関係から同値を示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.sizeLEIffCardLE

Conclusion "
### 証明を振り返る
`TextII.SizeLT α β` は、α の濃度が β 以下で、しかも等しくないという条件です。有限型についてはこの二つを要素数の比較に直せます。自然数では `m ≤ n` かつ `m ≠ n` は `m < n` と同値です。
"

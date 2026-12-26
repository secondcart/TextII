import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 13
Title "Cantor の定理"

Introduction "
第11問の単射と第12問の全単射の不存在は、`TextII.SizeLT` のどの条件に対応しますか。

第18回で定義した濃度の狭義不等式を、ここで一つの定理にまとめます。
"

/-- Cantor の定理。 -/
Statement (α : Type*) : TextII.SizeLT α (Set α) := by
  Hint "濃度の狭義不等式を、埋め込みの存在と同じ濃度ではないことに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第11問では、どの埋め込みで濃度の不等式を示しましたか。"
  Hint (hidden := true) "入力例　`exact TextII.cantorSizeLE {α}`"
  exact TextII.cantorSizeLE α
  Hint "残るのは全単射の不存在です。第12問を同じ型に適用します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoEquiv {α}`"
  exact TextII.cantorNoEquiv α

NewTheorem TextII.cantorSizeLE TextII.cantorNoEquiv

Conclusion "
### 紙の証明
各元 `a` を `{a}` に送る写像は単射なので、元の型の濃度は冪集合の濃度以下です。一方、対角集合はどの行とも異なるため、冪集合への全射は存在しません。全単射も存在しないので、冪集合の濃度のほうが真に大きいと分かります。
"

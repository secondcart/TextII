import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 19
Title "尾部の第 n 成分"

Introduction "
三進級数の値から、先頭の成分を外した残りの情報を取り出したいと思います。

この残りの列を「尾部」と呼び、`TextII.tailSeq s` と書きます。尾部の第 0 成分は、元の列の何番目の成分でしょうか。
"

/-- 尾部の第 n 成分。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  Hint "先頭を一つ除いた列の定義そのものです。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.tailSeq

NewTheorem tsum_nonneg Summable.tsum_le_tsum

Conclusion "
### 証明を振り返る
尾部では元の第 1 成分が第 0 成分に移ります。一般に尾部の第 n 成分は元の第 (n + 1) 成分です。この添字のずれを、次は重みに反映します。
"

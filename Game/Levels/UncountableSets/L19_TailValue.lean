import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 19
Title "尾部の第n成分"

Introduction "
`tailSeq s` は s から先頭を一つ除いた列です。元の添字 1, 2, 3 は新しい列のどの添字になるでしょうか。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。
"

/-- 尾部の第n成分。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  Hint (strict := true) "先頭を一つ除いた列の定義そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.tailSeq

Conclusion "
### 証明を振り返る
先頭を取り除くと、尾部の第 n 成分は元の第 n + 1 成分です。この添字のずれが三進級数の重みの 1/3 倍に対応します。
"

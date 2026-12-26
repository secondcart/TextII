import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 1
Title "すべて 0 の二値列"

Introduction "
第19回では有理数を一列に並べました。今度は、0 と 1 が無限に続く列を一本の対象として扱います。

`TextII.BitSeq` は `ℕ → Bool` です。位置を 0 から数え、`false` を 0、`true` を 1 と読みます。すべて 0 の列で位置を変えてみると、何が変わるでしょうか。
"

/-- すべて 0 の二値列。 -/
Statement (n : ℕ) : TextII.zeroSeq n = false := by
  Hint "添字を受け取っても同じ値を返す関数です。定義を開いた両辺を比べてください。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.zeroSeq

Conclusion "
### 証明を振り返る
`TextII.zeroSeq` はどの添字にも `false` を返す定数関数です。添字 n が未定でも、定義を読むだけで値が決まります。
"

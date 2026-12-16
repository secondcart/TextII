import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 31
Title "正の自然数の最小元は1"

Introduction "
最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `0 < ↑n` が分かると、どの条件に使えるでしょうか。
"

/-- 正の自然数の最小元は1。 -/
Statement (n : TextII.PosNat) : TextII.posOne ≤ n := by
  Hint (strict := true) "部分型に含まれる正値性を取り出します。途中で使う `0 < ↑{n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn := {n}.property`"
  have hn := n.property
  Hint (strict := true) "正の自然数の順序を通常の自然数の順序に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change 1 ≤ {n}.val`"
  change 1 ≤ n.val
  Hint (strict := true) "0より大きい自然数は1以上です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.noMultiplicativeBijection

Conclusion "
### 証明を振り返る
正の自然数はすべて 1 以上で、1 自身も正の自然数です。これで 1 が台集合に属する最小元だと分かります。
"

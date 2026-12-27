import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 31
Title "正の自然数の最小元は 1"

Introduction "
第29問では単位元に注目しました。今度は順序から決まる特別な元を探します。正の自然数全体で、どの元も下回れない数は何でしょうか。

`TextII.posOne` は正の自然数としての 1 です。`↑n` は自然数としての値 `n.val` を表します。
"

/-- 正の自然数の最小元は 1。 -/
Statement (n : TextII.PosNat) : TextII.posOne ≤ n := by
  Hint (strict := true) "部分型の条件から、値が正であることを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn := {n}.property`"
  have hn := n.property
  Hint "二つの正の自然数の比較を、自然数の不等式に直しましょう。"
  Hint (hidden := true) "入力例　`change 1 ≤ {n}.val`"
  change 1 ≤ n.val
  Hint "0 より大きい自然数はどこまで小さくなれますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.noMultiplicativeBijection

Conclusion "
### 証明を振り返る
正の自然数はどれも 1 以上です。1 自身もこの型の元なので、`TextII.posOne` は最小元です。
"

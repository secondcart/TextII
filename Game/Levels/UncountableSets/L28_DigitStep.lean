import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 28
Title "成分一致の帰納段階"

Introduction "
値の等しい任意の二列で第 n 成分が一致すると分かっているとします。この事実をどの二列に使えば、一つ先の成分を比べられますか。

第19問の添字の対応と第27問の等式を組み合わせます。
"

/-- 成分一致の帰納段階。 -/
Statement (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  Hint "一つ先の位置を比較したい二列を取り、三進級数の値が一致すると仮定します。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "尾部の値の一致を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.tailEq {a} {b} {h}`"
  have ht := TextII.tailEq a b h
  Hint "尾部に帰納法の仮定を適用します。尾部の第 n 成分は元の第 (n + 1) 成分です。"
  Hint (hidden := true) "入力例　`exact {ih} (TextII.tailSeq {a}) (TextII.tailSeq {b}) {ht}`"
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

NewTheorem TextII.tailEq

Conclusion "
### 証明を振り返る
尾部どうしも値が等しいので、帰納法の仮定を二つの尾部に適用できます。そこで一致した第 n 成分は、元の二列の第 (n + 1) 成分です。
"

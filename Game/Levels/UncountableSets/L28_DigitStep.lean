import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 28
Title "成分一致の帰納段階"

Introduction "
帰納する対象は列の成分番号です。尾部にも仮定を使えるように、「どの二列を取っても」と量化したまま帰納します。

列を任意のものとして取り、値の等号を仮定します。
"

/-- 成分一致の帰納段階。 -/
Statement (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  Hint (strict := true) "列を任意のものとして取り、値の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "尾部の値の一致を取り出します。途中で使う `TextII.ternary (TextII.tailSeq {a}) = TextII.ternary (TextII.tailSeq {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.tailEq {a} {b} {h}`"
  have ht := TextII.tailEq a b h
  Hint (strict := true) "尾部に帰納法の仮定を適用します。尾部の第n成分は元の第n+1成分です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ih} (TextII.tailSeq {a}) (TextII.tailSeq {b}) {ht}`"
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

NewTheorem TextII.tailEq

Conclusion "
### 証明を振り返る
尾部同士にも値の一致が引き継がれます。尾部の第 n 成分に帰納仮定を使えば、元の二列の第 n + 1 成分が一致します。
"

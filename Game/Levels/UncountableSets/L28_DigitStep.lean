import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 28
Title "成分一致の帰納段階"

Introduction "成分一致の帰納段階。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 成分一致の帰納段階。 -/
Statement (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  Hint "列を任意のものとして取り、値の等号を仮定します。"
  intro a b h
  Hint "尾部の値の一致を取り出します。"
  have ht := TextII.tailEq a b h
  Hint "尾部に帰納法の仮定を適用します。尾部の第n成分は元の第n+1成分です。"
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

NewTheorem TextII.tailEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 19
Title "尾部の第n成分"

Introduction "尾部の第n成分。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 尾部の第n成分。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  Hint "先頭を一つ除いた列の定義そのものです。"
  rfl

NewDefinition TextII.tailSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

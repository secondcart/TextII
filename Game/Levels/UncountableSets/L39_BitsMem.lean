import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 39
Title "1の位置を部分集合にする"

Introduction "1の位置を部分集合にする。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 1の位置を部分集合にする。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  Hint "bitsToSet の定義を読むだけで同値が成立します。"
  rfl

NewDefinition TextII.bitsToSet

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

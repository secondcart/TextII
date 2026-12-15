import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 41
Title "集合を列に変換して復元する"

Introduction "集合を列に変換して復元する。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 集合を列に変換して復元する。 -/
Statement (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の自然数の所属を比較します。"
  intro n
  Hint "所属を判定した真偽値が true であることと所属そのものは同値です。"
  simp [TextII.bitsToSet, TextII.setToBits]

NewTheorem TextII.setRoundTrip

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

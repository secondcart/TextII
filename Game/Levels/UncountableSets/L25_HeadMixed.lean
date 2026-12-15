import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 25
Title "異なる先頭なら三進級数の値も異なる"

Introduction "異なる先頭なら三進級数の値も異なる。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 異なる先頭なら三進級数の値も異なる。 -/
Statement (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  Hint "二つの級数の値が等しいと仮定します。"
  intro h
  Hint "a の値は1/3以下です。"
  have h₁ := TextII.headZeroUpper a ha
  Hint "b の値は2/3以上です。"
  have h₂ := TextII.headOneLower b hb
  Hint "二つの範囲は交わらないので矛盾します。"
  linarith

NewTheorem TextII.headZeroUpper TextII.headOneLower

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"

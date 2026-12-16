import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 1
Title "0–1無限列の成分"

Introduction "BitSeq は ℕ → Bool の別名です。自然数 n が列の位置、zeroSeq n がその成分です。"

/-- 0–1無限列の成分。 -/
Statement (n : ℕ) : TextII.zeroSeq n = false := by
  Hint "定義によってどの添字でも false です。 で定義上の等号を証明します。"
  Hint (hidden := true) "定義によってどの添字でも false です。`rfl` で定義上の等号を証明します。"
  rfl

NewDefinition TextII.zeroSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"

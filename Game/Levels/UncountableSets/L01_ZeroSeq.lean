import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 1
Title "0–1無限列の成分"

Introduction "
BitSeq は ℕ → Bool の別名です。自然数 n が列の位置、zeroSeq n がその成分です。
"

/-- 0–1無限列の成分。 -/
Statement (n : ℕ) : TextII.zeroSeq n = false := by
  Hint (strict := true) "定義によってどの添字でも false です。定義上の等号を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.zeroSeq

Conclusion "
### 証明を振り返る
零列では、どの添字に対しても出力は false です。無限列全体を一つの関数として指定するには、このように各成分を決めれば十分です。
"

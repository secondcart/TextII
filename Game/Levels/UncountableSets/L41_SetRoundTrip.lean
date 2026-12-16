import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 41
Title "集合を列に変換して復元する"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

任意の元を一つ選び、左右の集合への所属が同じ条件になるかを調べましょう。
"

/-- 集合を列に変換して復元する。 -/
Statement (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の自然数の所属を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "所属を判定した真偽値が true であることと所属そのものは同値です。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.bitsToSet, TextII.setToBits]`"
  simp [TextII.bitsToSet, TextII.setToBits]

NewTheorem TextII.setRoundTrip

Conclusion "
### 証明を振り返る
集合への所属を二値で記録し、true の位置を集め直すと、各 n の所属条件が元に戻ります。外延性から二つの集合は等しくなります。
"

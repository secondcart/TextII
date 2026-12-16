import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 3
Title "0–1無限列全体は空でない"

Introduction "
`BitSeq` は自然数から Bool への関数です。0 番目から順に false と true をそれぞれ 0 と 1 のように読んでください。

ここで示すのは `Nonempty TextII.BitSeq` です。
"

/-- 0–1無限列全体は空でない。 -/
Statement : Nonempty TextII.BitSeq := by
  Hint (strict := true) "すべての成分が0の列を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.zeroSeq⟩`"
  exact ⟨TextII.zeroSeq⟩

NewDefinition TextII.BitSeq

Conclusion "
### 証明を振り返る
無限列の全体が空でないことには、一列を具体的に与えれば十分です。すべての成分を false とする零列が使えます。
"

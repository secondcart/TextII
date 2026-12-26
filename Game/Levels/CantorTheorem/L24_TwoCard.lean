import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 24
Title "Bool の要素数を調べる"

Introduction "
第23問と同じ結論を、今度は左右の要素数だけで確かめます。入力として使える `Bool` の値はいくつありますか。

有限型の要素数は `Fintype.card` で表せます。
"

/-- Bool の要素数を調べる。 -/
Statement : Fintype.card Bool = 2 := by
  Hint "`Bool` の要素数についての等式は、有限の計算で真偽を判定できます。"
  Hint (hidden := true) "入力例　`decide`"
  decide

Conclusion "
### 証明を振り返る
`Bool` の値は `false` と `true` で、それぞれ一度ずつ数えると 2 個です。次は、二つの値を使って作れる部分集合を数えます。
"

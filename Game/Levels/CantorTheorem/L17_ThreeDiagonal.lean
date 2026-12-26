import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 17
Title "三元集合の表から対角集合を求める"

Introduction "
三つの行番号のうち、自分の行に入らないものはどれでしょうか。まず各行で、行番号と同じ名前を探してください。

| 行番号 | 行に書かれた集合 |
| --- | --- |
| `one` | `{one, two}` |
| `two` | `∅` |
| `three` | `{one, three}` |

Lean では行番号の型を `TextII.CantorThree`、表を `TextII.cantorThreeMap` と書きます。
"

/-- 三元集合の表から対角集合を求める。 -/
Statement : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  Hint "集合の外延性を使って、行番号を一つ固定します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "{x} の三つの場合に分けてから、対角集合と表の定義で所属を調べます。"
  Hint (hidden := true) "入力例　`cases {x} <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]`"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

NewDefinition TextII.CantorThree TextII.cantorThreeMap

Conclusion "
### 証明を振り返る
`one` は最初の行に、`three` は最後の行に入っています。中央の行は空なので `two` はそこに入りません。したがって対角集合は `{two}` です。入力の `one` などは三つの値に付けた名前です。
"

import Game.Topics.Inference

World "Inference"
Level 2
Title "真理値表を計算する：Bool と decide"

Introduction "
`Bool` の値 `true` と `false` を使って、含意の真理値を計算します。`TextII.implicationBool p q` の定義は `!p || q` です。`!` は否定、`||` は「または」を表します。

| 前件 `p` | 後件 `q` | 含意の値 |
| --- | --- | --- |
| `true` | `true` | `true` |
| `true` | `false` | `false` |
| `false` | `true` | `true` |
| `false` | `false` | `true` |

ゴールには、表の上から順に四つの等式が `∧` で並んでいます。式の計算結果は `Bool` の値で、その値が表の値に等しいという主張は `Prop` です。各行の等式を `decide` で確かめましょう。
"

/-- 真理値表を計算する：Bool と decide。 -/
Statement : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  Hint "表の1行目に対応する等式と、残り3行に対応する連言に分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前提も結論も真なら、含意は真です。"
  Hint (hidden := true) "入力例　`decide`"
  decide
  Hint "次は前提だけが真という行を取り出しましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前提が真で結論が偽のときだけ、含意は偽になります。"
  Hint (hidden := true) "入力例　`decide`"
  decide
  Hint "前提が偽の残り二行を、結論の真偽で切り分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前提が偽で結論が真の行です。含意が破れる条件はそろいません。"
  Hint (hidden := true) "入力例　`decide`"
  decide
  Hint "前提も結論も偽の場合、前提が成立しないので含意は真です。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewDefinition TextII.implicationBool

Conclusion "
### 証明を振り返る
含意を破るのは前提が真で結論が偽の一行だけです。前提が偽の二行で含意が真になるのは、前提が満たされたときの約束には違反しないからです。
"

import Game.Topics.Inference

World "Inference"
Level 2
Title "真理値表を計算する：Bool と decide"

Introduction "
`Prop` は証明する命題、`Bool` は計算するデータです。`TextII.implicationBool p q` は `!p || q` と定義されています。四つの入力に対する計算結果を、等式という命題として確認します。`decide` は具体的で決定可能なゴールを計算して証明します。
"

/-- 真理値表を計算する：Bool と decide。 -/
Statement : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  Hint (strict := true) "先頭の行と残りの三行を「かつ」の位置で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前提も結論も真なら、含意は真です。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "次は前提だけが真という行を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前提が真で結論が偽のときだけ、含意は偽になります。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "前提が偽の残り二行を、結論の真偽で切り分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前提が偽で結論が真の行です。含意が破れる条件はそろいません。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "前提も結論も偽の場合、前提が成立しないので含意は真です。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.implicationBool

Conclusion "
### 証明を振り返る
含意を破るのは前提が真で結論が偽の一行だけです。前提が偽の二行で含意が真になるのは、前提が満たされたときの約束には違反しないからです。
"

import Game.Topics.Inference

World "Inference"
Level 2
Title "真理値表を計算する：Bool と decide"

Introduction "
`Prop` は証明する命題、`Bool` は計算するデータです。`TextII.implicationBool p q` は `!p || q` と定義されています。四つの入力に対する計算結果を、等式という命題として確認します。`decide` は具体的で決定可能なゴールを計算して証明します。
"

/-- 真理値表を計算する：Bool と decide。表示された命題を証明してください。 -/
Statement : TextII.implicationBool true true = true ∧
    TextII.implicationBool true false = false ∧
    TextII.implicationBool false true = true ∧
    TextII.implicationBool false false = true := by
  Hint "四つの等式は右結合の連言になっています。 で最初の等式と残りを分けます。"
  Hint (hidden := true) "四つの等式は右結合の連言になっています。`constructor` で最初の等式と残りを分けます。"
  constructor
  Hint "具体的な Bool の計算なので  が使えます。"
  Hint (hidden := true) "具体的な Bool の計算なので `decide` が使えます。"
  decide
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "残り三つの連言を `constructor` で分けます。"
  constructor
  Hint "決定可能な命題を計算で確認する。"
  Hint (hidden := true) "真から偽への含意の値は偽です。`decide`。"
  decide
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "残り二つを `constructor` で分けます。"
  constructor
  Hint "決定可能な命題を計算で確認する。"
  Hint (hidden := true) "前件が偽、後件が真の場合です。`decide`。"
  decide
  Hint "決定可能な命題を計算で確認する。"
  Hint (hidden := true) "前件も後件も偽の場合です。`decide`。"
  decide

NewDefinition TextII.implicationBool

Conclusion "
真理値表の結果は順に真・偽・真・真です。含意が偽になるのは前件が真で後件が偽のときだけです。ここでは Bool の計算結果を確認したのであって、任意の Prop を計算で判定したのではありません。
"

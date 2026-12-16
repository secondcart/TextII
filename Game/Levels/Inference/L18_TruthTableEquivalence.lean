import Game.Topics.Inference

World "Inference"
Level 18
Title "演習5.2(1a)：真理値表で同値を確認する"

Introduction "
`TextII.implicationTable p q` は `if p then q else true` と定義されています。第2問の `!p || q` と、任意の Bool の入力で一致することを示しましょう。Bool は false と true の二つのコンストラクタを持つため、`cases` で全場合を調べられます。
"

/-- 演習5.2(1a)：真理値表で同値を確認する。表示された命題を証明してください。 -/
Statement (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`cases p` で p が false と true の場合に分けます。"
  cases p
  Hint "先頭の p=false の場合で  を実行します。"
  Hint (hidden := true) "先頭の p=false の場合で `cases q` を実行します。"
  cases q
  Hint "p=false、q=false の等式を  で証明します。"
  Hint (hidden := true) "p=false、q=false の等式を `decide` で証明します。"
  decide
  Hint "p=false、q=true の等式も 。"
  Hint (hidden := true) "p=false、q=true の等式も `decide`。"
  decide
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "p=true の場合に戻りました。`cases q`。"
  cases q
  Hint "p=true、q=false の等式を 。"
  Hint (hidden := true) "p=true、q=false の等式を `decide`。"
  decide
  Hint "最後の p=true、q=true も 。"
  Hint (hidden := true) "最後の p=true、q=true も `decide`。"
  decide

NewTactic «cases»
NewDefinition TextII.implicationTable

Conclusion "
二つの Bool に対して四通りをすべて調べました。`decide` で個別の等式を証明しています。これは真理値表の確認であり、次の問題の任意の Prop に対する証明とは区別されます。
"

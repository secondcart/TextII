import Game.Topics.Inference

World "Inference"
Level 18
Title "真理値表で同値を確認する"

Introduction "
`TextII.implicationTable p q` は `if p then q else true` と定義されています。第2問の `!p || q` と、任意の Bool の入力で一致することを示しましょう。Bool は false と true の二つのコンストラクタを持つため、`cases` で全場合を調べられます。
"

/-- 真理値表で同値を確認する。 -/
Statement (p q : Bool) : TextII.implicationTable p q = (!p || q) := by
  Hint (strict := true) "真理値には偽と真の二つしかありません。まず前提 p で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {p}`"
  cases p
  Hint (strict := true) "前提が偽の二行を、結論 q が偽か真かで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {q}`"
  cases q
  Hint (strict := true) "両方が偽の行では、前提の否定が真になります。表の値と比較します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "前提が偽で結論が真の行では、選言のどちらの側も真です。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "今度は前提が真の二行です。結論の値を分けて調べます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {q}`"
  cases q
  Hint (strict := true) "真から偽への含意だけが偽になる行です。右辺でも二つの候補がともに偽になります。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "両方が真なら右辺は結論の側で真です。表の最後の行を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewTactic «cases»
NewDefinition TextII.implicationTable

Conclusion "
### 紙の証明
p と q の真偽には四通りあります。含意が偽になるのは p が真で q が偽の一通りです。「p でない、または q」もこの一通りに限って偽なので、二つの真理値は一致します。

二つの Bool に対して四通りをすべて調べました。`decide` で個別の等式を証明しています。これは真理値表の確認であり、次の問題の任意の Prop に対する証明とは区別されます。
"

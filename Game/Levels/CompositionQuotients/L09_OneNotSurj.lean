import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 9
Title "中間集合の反例：最初は非全射"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

oneToTwo は常に false を返すため true に到達しません。
"

/-- 中間集合の反例：最初は非全射。 -/
Statement : ¬ Function.Surjective TextII.oneToTwo := by
  Hint (strict := true) "全射であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "true に到達する入力を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} true with ⟨a, ha⟩`"
  rcases h true with ⟨a, ha⟩
  Hint (strict := true) "false と true の等号は成立し得ません。"
  Hint (hidden := true) (strict := true) "入力例　`cases {ha}`"
  cases ha

NewTheorem TextII.middleCompBijective

Conclusion "
### 証明を振り返る
一つ目の写像が使う中間の値は false だけです。true には原像がないので、合成が全射でも一つ目は全射とは限りません。
"

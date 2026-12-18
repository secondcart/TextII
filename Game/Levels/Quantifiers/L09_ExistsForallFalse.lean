import Game.Topics.Quantifiers

World "Quantifiers"
Level 9
Title "すべての実数より大きい実数は存在しない"

Introduction "
第8問の `∀ x` と `∃ y` の順序を入れ替えてみます。今度は一つの `y` を先に選び、どんな `x` に対しても同じ `y` を使う必要があります。ゴールの外側の `¬` に注意しましょう。
"

/-- すべての実数より大きい実数は存在しない。 -/
Statement : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  Hint "すべての実数より大きい実数が一つ存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "候補と、その候補がどの実数よりも大きいという性質を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨y, hy⟩`"
  rcases h with ⟨y, hy⟩
  Hint (strict := true) "「どの実数よりも大きい」という条件を破るには、候補とどんな実数を比べればよいでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : {y} > {y} := {hy} {y}`"
  have hbad : y > y := hy y
  Hint "得られた不等式の左右を比べましょう。厳密な大小関係が成り立つでしょうか。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
`x` に候補 `y` 自身を代入することもできます。すると `y > y` となり、矛盾します。第8問で使えた「`x` を見てから `y` を選ぶ」という方法は、順序を入れ替えると使えません。

### 紙で考える課題
第8問の式と、第9問の外側の `¬` を外した式をそれぞれ日本語で読んでください。`y` を選び直せるのはどちらですか。二つの式と、`¬` を戻した第9問の真偽も答えてください。
"

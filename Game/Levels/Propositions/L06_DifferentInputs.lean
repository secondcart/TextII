import Game.Topics.Propositions

World "Propositions"
Level 6
Title "同じ命題関数でも真偽は変わる"

Introduction "
`SquareGreaterThanOne (x : ℝ) : Prop` は `x ^ 2 > 1` と定義されています。3を入れると真ですが、1を入れると偽です。
変数の値をまだ指定していない式に、単独の真偽を割り当てることはできません。今回は二つの入力に対する主張を `∧` でつないでいます。
"

/-- 同じ命題関数でも真偽は変わる。表示された命題を証明してください。 -/
Statement : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で真である場合と偽である場合の二つのゴールに分けます。"
  constructor
  Hint "定義を展開する。"
  Hint (hidden := true) "先頭のゴールで `unfold SquareGreaterThanOne` を実行しましょう。"
  unfold SquareGreaterThanOne
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "3² > 1 を `norm_num` で確認します。"
  norm_num
  Hint "次のゴールも  で開きます。否定の中の定義も展開されます。"
  Hint (hidden := true) "次のゴールも `unfold SquareGreaterThanOne` で開きます。否定の中の定義も展開されます。"
  unfold SquareGreaterThanOne
  Hint "1² > 1 は成り立ちません。 で否定を証明しましょう。"
  Hint (hidden := true) "1² > 1 は成り立ちません。`norm_num` で否定を証明しましょう。"
  norm_num

NewDefinition SquareGreaterThanOne

Conclusion "
3² = 9 > 1 ですが、1² = 1 なので 1² > 1 は偽です。
命題関数は入力ごとに命題を返します。ある入力で真であることから、すべての入力で真だとは言えません。
"

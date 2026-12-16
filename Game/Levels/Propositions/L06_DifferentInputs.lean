import Game.Topics.Propositions

World "Propositions"
Level 6
Title "同じ命題関数でも真偽は変わる"

Introduction "
`SquareGreaterThanOne (x : ℝ) : Prop` は `x ^ 2 > 1` と定義されています。3を入れると真ですが、1を入れると偽です。
変数の値をまだ指定していない式に、単独の真偽を割り当てることはできません。今回は二つの入力に対する主張を `∧` でつないでいます。
"

/-- 同じ命題関数でも真偽は変わる。 -/
Statement : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  Hint (strict := true) "二乗が 1 より大きい例と、大きくない例を一つずつ確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "最初は 3 が入力です。述語を開いて、何を 1 と比べるか確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`unfold SquareGreaterThanOne`"
  unfold SquareGreaterThanOne
  Hint (strict := true) "3 の二乗は 9 です。9 と 1 の大小を確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "次は入力が 1 です。否定の内側の述語だけを不等式に戻しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`unfold SquareGreaterThanOne`"
  unfold SquareGreaterThanOne
  Hint (strict := true) "1 の二乗はちょうど 1 です。等しい場合に厳密な不等式が成り立つでしょうか？"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition SquareGreaterThanOne

Conclusion "
### 紙の証明
3² = 9 > 1 ですが、1² = 1 なので 1² > 1 は偽です。
命題関数は入力ごとに命題を返します。ある入力で真であることから、すべての入力で真だとは言えません。
"

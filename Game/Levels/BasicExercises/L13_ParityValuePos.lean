import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 13
Title "番号が正である"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

自然数は1から始まります。falseを0、trueを1とみなします。
"

/-- 番号が正である。 -/
Statement (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  Hint (strict := true) "ビットの二通りを考えます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b}`"
  cases b
  Hint (strict := true) "falseの場合の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < 2 * {n} - 1`"
  change 0 < 2 * n - 1
  Hint (strict := true) "nの正値性から従います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "trueの場合の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < 2 * {n}`"
  change 0 < 2 * n
  Hint (strict := true) "nの正値性から従います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.parityValue
NewTheorem TextII.reviewClassEqIff

Conclusion "
### 紙の証明
n は正の自然数だから 1 以上である。ビットが false なら番号は 2n−1 で 1 以上、true なら 2n で 2 以上となる。どちらも正の番号である。
"

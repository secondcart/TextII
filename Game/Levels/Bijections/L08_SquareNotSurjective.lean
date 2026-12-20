import Game.Topics.Bijections

World "Bijections"
Level 8
Title "平方写像は全射でない"

Introduction "
第7問では同じ値に写る入力が複数ありました。今度は逆に、実数をいくら探しても二乗して得られない値があるか調べましょう。
"

/-- 平方写像は全射でない。 -/
Statement : ¬ Function.Surjective TextII.squareMap := by
  Hint "平方写像が全射だと仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "二乗では得られない実数はどれでしょうか。その値に全射性 {hf} を使ってみましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} (-1) with ⟨x, hx⟩`"
  rcases hf (-1) with ⟨x, hx⟩
  Hint "仮定 {hx} を、{x} の二乗についての式に読み替えましょう。"
  Hint (hidden := true) "入力例　`change {x} ^ 2 = -1 at {hx}`"
  change x ^ 2 = -1 at hx
  Hint (strict := true) "どんな実数 {x} を二乗しても成り立つ不等式は何ですか。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "選んだ出力の符号は、平方の非負性と両立しますか。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
−1 を出力する実数があるなら、その平方は負になります。平方は常に非負なので、終域にある −1 に原像はありません。
"

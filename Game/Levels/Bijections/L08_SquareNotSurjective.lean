import Game.Topics.Bijections

World "Bijections"
Level 8
Title "平方写像は全射でない"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

終域は実数全体ですが、平方写像の像は非負の実数です。
"

/-- 平方写像は全射でない。 -/
Statement : ¬ Function.Surjective TextII.squareMap := by
  Hint (strict := true) "平方写像が全射だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "出力 -1 を選び、それに対応する入力 x と等号 hx を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} (-1) with ⟨x, hx⟩`"
  rcases hf (-1) with ⟨x, hx⟩
  Hint (strict := true) "平方写像の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ^ 2 = -1 at {hx}`"
  change x ^ 2 = -1 at hx
  Hint (strict := true) "平方は非負であることを追加します。途中で使う `0 ≤ {x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint (strict := true) "{x} の平方が -1 であることと非負性は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
−1 を出力する実数があるなら、その平方は負になります。平方は常に非負なので、終域にある −1 に原像はありません。
"

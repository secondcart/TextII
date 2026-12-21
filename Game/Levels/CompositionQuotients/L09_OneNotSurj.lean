import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 9
Title "中間集合の反例：最初は非全射"

Introduction "
第8問の合成の途中で、`Bool` の元はすべて使われたでしょうか。`TextII.oneToTwo` の入力を動かしても届かない値を探しましょう。
"

/-- 中間集合の反例：最初は非全射。 -/
Statement : ¬ Function.Surjective TextII.oneToTwo := by
  Hint "もし全射なら、中間の型のどの元にも届くはずです。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "`TextII.oneToTwo` の定義を見てください。どの値に対して {h} を使えば矛盾するでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} true with ⟨a, ha⟩`"
  rcases h true with ⟨a, ha⟩
  Hint "出力の等号 {ha} は、異なる二つの構成子を等しいとしています。"
  Hint (hidden := true) "入力例　`cases {ha}`"
  cases ha

NewTheorem TextII.middleCompBijective

Conclusion "
### 証明を振り返る
一つ目の写像が使う中間の値は `false` だけです。`true` には原像がないので、合成が全射でも一つ目は全射とは限りません。
"

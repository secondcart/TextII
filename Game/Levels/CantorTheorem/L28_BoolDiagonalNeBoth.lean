import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 28
Title "Bool の対角集合と二つの行を比べる"

Introduction "
第27問の対角集合は、一行目とはどの元の所属が違いますか。二行目と比べるときも同じ元を使えますか。

表の中で違いを見つけたら、第6問の一般的な証明と照らし合わせましょう。
"

/-- Bool の対角集合と二つの行を比べる。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  Hint "ゴールの連言を、一行目との不一致と二行目との不一致に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第6問の行番号に `false` を使うと、最初の不一致が得られます。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorTwoMap false`"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  Hint "もう一つの行番号 `true` についても、同じ定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorTwoMap true`"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

NewTheorem TextII.cantorBoolDiagonal

Conclusion "
### 紙の証明
対角集合は `false` を含まず、`false` の行はそれを含みます。また、対角集合は `true` を含み、`true` の行はそれを含みません。行ごとに所属が異なる元を一つずつ示せるので、対角集合は両方の行と異なります。

### 紙で考える課題
自然数で行と列に番号を付けた二値の表 `b` を考えます。`b n m` が `true` のときだけ、列番号 `m` を第 `n` 行の集合 `F n` に入れます。

対角成分 `b n n` を反転してできる列の、`true` の位置を集めてください。これは `F` のどんな集合ですか。第20回第43問を学んだ方は、二値列の対角線論法と今回の `α = ℕ` の場合を比べましょう。
"

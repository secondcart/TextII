import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 37
Title "符号反転は加法を保つ"

Introduction "
第36問の全単射について、和の符号を反転する操作と、それぞれの符号を反転して足す操作は一致するでしょうか。
"

/-- 符号反転は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.negEquiv := by
  Hint "加法を保つという条件に、二つの整数を入れます。"
  Hint (hidden := true) "入力例　`intro m n`"
  intro m n
  Hint "`TextII.negEquiv` を符号反転の式に戻します。"
  Hint (hidden := true) "入力例　`change -({m} + {n}) = -{m} + -{n}`"
  change -(m + n) = -m + -n
  Hint "分配法則で確かめられる等式を `ring` で示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.negEquivBijective

Conclusion "
### 紙の証明
任意の整数 `m, n` について、和の符号を反転すると `−(m + n) = (−m) + (−n)` です。これは各整数の符号を反転してから加えた値と一致するので、加法を保ちます。
"

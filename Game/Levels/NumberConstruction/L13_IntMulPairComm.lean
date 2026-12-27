import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 13
Title "代表元の乗法は可換"

Introduction "
第12問を第二因子の取り替えにも使うため、二つの因子を交換してみます。積の組は成分ごとに一致するでしょうか。
"

/-- 代表元の乗法は可換。 -/
Statement (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  Hint "組そのものの等号なので、`Prod.ext` で二つの成分に分けます。"
  Hint (hidden := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint "第一成分に集めた二つの積を書き出します。"
  Hint (hidden := true) "入力例　`simp only [TextII.intMulPair]`"
  simp only [TextII.intMulPair]
  Hint "同じ符号どうしを掛けた項が左右で一致するか、多項式として整理します。"
  Hint (hidden := true) "入力例　`ring`"
  ring
  Hint "続いて、引く分に対応する第二成分を開きます。"
  Hint (hidden := true) "入力例　`simp only [TextII.intMulPair]`"
  simp only [TextII.intMulPair]
  Hint "交差する二つの積は足す順序も入れ替わります。再び多項式を整理します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.intMulLeft

Conclusion "
### 証明を振り返る
第一成分は ac + bd、第二成分は ad + bc です。因子を交換しても各成分は同じです。今回は同値類に移る前に組どうしが一致しました。
"

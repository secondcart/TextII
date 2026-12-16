import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 28
Title "有理数の加法は代表元によらない"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

中間の代表元を指定します。
"

/-- 有理数の加法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  Hint (strict := true) "中間の代表元を指定します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.ratRelTrans _ (TextII.ratAddPair {p'} {q}) _`"
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  Hint (strict := true) "第一の取り替えです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.ratAddLeft {p} {p'} {q} {hp}`"
  exact TextII.ratAddLeft p p' q hp
  Hint (strict := true) "第二の取り替えです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.ratAddRight {p'} {q} {q'} {hq}`"
  exact TextII.ratAddRight p' q q' hq

NewTheorem TextII.ratAddRight

Conclusion "
### 証明を振り返る
まず第一の代表元だけを替えた和を中間に置き、次に第二の代表元を替えます。同値関係の推移性から両方を替えた和も元の和と同値です。
"

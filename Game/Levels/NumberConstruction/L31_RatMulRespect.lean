import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 31
Title "有理数の乗法は代表元によらない"

Introduction "
二つの分数を掛けるとき、第一の分数だけを取り替えた中間の積を経由します。そこで同値性の推移性を使います。
"

/-- 有理数の乗法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  Hint (strict := true) "中間の代表元を指定します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.ratRelTrans _ (TextII.ratMulPair {p'} {q}) _`"
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  Hint (strict := true) "第一代表元を変えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.ratMulLeft {p} {p'} {q} {hp}`"
  exact TextII.ratMulLeft p p' q hp
  Hint (strict := true) "第二代表元を変えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.ratMulRight {p'} {q} {q'} {hq}`"
  exact TextII.ratMulRight p' q q' hq

NewTheorem TextII.ratMulRight

Conclusion "
### 紙の証明
第一の代表元だけを取り替えて得た積は元の積と同値である。その積の第二の代表元を取り替えても同値である。二つの結果を推移性で結べば、両方を取り替えた積も元の積と同値である。
"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 31
Title "有理数の乗法は代表元によらない"

Introduction "
第28問では一方の代表元だけを替えた和を中間に置きました。積については、どの組を中間に置けばよいでしょうか。
"

/-- 有理数の乗法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  Hint "推移性の中間に、第一因子だけが新しい積を指定します。"
  Hint (hidden := true) "入力例　`apply TextII.ratRelTrans _ (TextII.ratMulPair {p'} {q}) _`"
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  Hint "第二因子が共通の二つの積を第29問で比べます。"
  Hint (hidden := true) "入力例　`exact TextII.ratMulLeft {p} {p'} {q} {hp}`"
  exact TextII.ratMulLeft p p' q hp
  Hint "第一因子が共通の二つの積を第30問で比べます。"
  Hint (hidden := true) "入力例　`exact TextII.ratMulRight {p'} {q} {q'} {hq}`"
  exact TextII.ratMulRight p' q q' hq

NewTheorem TextII.ratMulRight

Conclusion "
### 紙の証明
第一因子を替えても積は同値であり、続いて第二因子を替えても同値です。交差積による関係は推移的なので、どちらの代表元を選んでも積は同じ類になります。
"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 14
Title "両方の代表元を取り替える"

Introduction "
(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

中間に第一代表元だけを変えた組を置きます。
"

/-- 両方の代表元を取り替える。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  Hint (strict := true) "中間に第一代表元だけを変えた組を置きます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.intRelTrans _ (TextII.intMulPair {p'} {q}) _`"
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  Hint (strict := true) "第一代表元の取り替えを適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intMulLeft {p} {p'} {q} {hp}`"
  exact TextII.intMulLeft p p' q hp
  Hint (strict := true) "第二代表元を第一に移します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intMulPairComm {p'} {q}, TextII.intMulPairComm {p'} {q'}]`"
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  Hint (strict := true) "第一代表元の取り替えを再利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intMulLeft {q} {q'} {p'} {hq}`"
  exact TextII.intMulLeft q q' p' hq

NewTheorem TextII.intMulPairComm

Conclusion "
### 紙の証明
まず第一の代表元だけを取り替えても積は同値である。次に乗法の可換性を用いて第二の代表元を先頭に移し、同じ結果を適用する。元の順に戻し、二つの同値性を推移性でつなげばよい。
"

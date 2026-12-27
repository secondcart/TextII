import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 14
Title "整数の乗法で両方の因子を取り替える"

Introduction "
第12問で替えられるのは第一因子です。第13問の交換を挟むと、第二因子も同じ定理で替えられますか。
"

/-- 整数の乗法で両方の因子を取り替える。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  Hint "二つを一度に替えず、第一因子だけを替えた積を推移性の中間に置きます。"
  Hint (hidden := true) "入力例　`apply TextII.intRelTrans _ (TextII.intMulPair {p'} {q}) _`"
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  Hint "第12問で最初の取り替えを済ませます。"
  Hint (hidden := true) "入力例　`exact TextII.intMulLeft {p} {p'} {q} {hp}`"
  exact TextII.intMulLeft p p' q hp
  Hint "残る二つの積で、取り替えたい因子をどちらも左に移します。"
  Hint (hidden := true) "入力例　`rw [TextII.intMulPairComm {p'} {q}, TextII.intMulPairComm {p'} {q'}]`"
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  Hint "もう一度第12問を使い、今度は第二因子についての仮定を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.intMulLeft {q} {q'} {p'} {hq}`"
  exact TextII.intMulLeft q q' p' hq

NewTheorem TextII.intMulPairComm

Conclusion "
### 紙の証明
まず第一因子だけを同値な代表元に替えます。次に各積の因子を交換してから、同じ議論で残りの因子を替えます。二つの同値性を推移性でつなぐと、両因子を替えても積の類は変わりません。
"

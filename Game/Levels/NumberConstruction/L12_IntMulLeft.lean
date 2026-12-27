import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 12
Title "整数の乗法で第一因子を取り替える"

Introduction "
差の積 (a − b)(c − d) を展開すると、足す項と引く項はそれぞれ何ですか。

`TextII.intMulPair` はそれらを二成分にまとめます。まず第二因子を固定し、第一因子だけを同値な組に替えます。
"

/-- 整数の乗法で第一因子を取り替える。 -/
Statement (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  Hint "第一因子の取り替えを許す等式を `{h}` に表示します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint "`TextII.intMul_balance` で、第二因子の各成分に掛かる係数をまとめます。"
  Hint (hidden := true) "入力例　`rw [TextII.intMul_balance]`"
  rw [TextII.intMul_balance]
  Hint "左右で入れ替わった係数は仮定の二つの交差和です。同じ式にそろえます。"
  Hint (hidden := true) "入力例　`rw [{h}]`"
  rw [h]

NewDefinition TextII.intMulPair
NewTheorem TextII.intAddFive TextII.intMul_balance

Conclusion "
### 紙の証明
(a, b) と (a′, b′) が同値なら a + b′ = b + a′ です。第二因子を (c, d) とすると、積の交差和は一方が (a + b′)c + (b + a′)d、他方が (b + a′)c + (a + b′)d です。係数が等しいので二つの積は同値です。
"

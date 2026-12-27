import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 16
Title "符号の反転も代表元によらない"

Introduction "
(a, b) の二成分を交換すると、差の符号はどうなりますか。この操作がどの代表元でも同じ答えを与えるか調べます。
"

/-- 符号の反転も代表元によらない。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  Hint "交換前の関係を `{h}` に交差和で書きます。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint "目標では二つの組の成分がそれぞれ逆です。交換後の交差和を表示します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "仮定にある等式の左右を逆にすれば、目標に一致します。"
  Hint (hidden := true) "入力例　`exact {h}.symm`"
  exact h.symm

NewTheorem TextII.intMulMk

Conclusion "
### 証明を振り返る
二組の成分をそれぞれ交換すると、交差和の等式の左右が逆になるだけです。同値な組を交換しても同値なので、類の上で反数を定められます。
"

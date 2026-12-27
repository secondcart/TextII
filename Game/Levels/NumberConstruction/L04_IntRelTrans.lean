import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 4
Title "整数の関係：推移性"

Introduction "
第3問では一つの等式を使いました。二つの等式から中間の組を消すには、両辺に何が共通していればよいでしょうか。
"

/-- 整数の関係：推移性。 -/
Statement (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  Hint "`{hpq}` を、最初の組と中間の組の交差和に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {hpq}`"
  rw [TextII.intRel_iff] at hpq
  Hint "`{hqr}` にも同じ書き換えを行い、中間の組の二成分を探します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {hqr}`"
  rw [TextII.intRel_iff] at hqr
  Hint "両端の組について、最後に残したい交差和を表示しましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "仮定を足すと中間の組の二成分が両辺に一度ずつ現れます。共通分を消します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRelSymm

Conclusion "
### 紙の証明
(a, b)、(c, d)、(e, f) の間で a + d = b + c と c + f = d + e が成り立つとします。辺々を足し、両辺から c + d を消すと a + f = b + e です。したがって両端の組も同値です。
"

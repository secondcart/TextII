import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 64
Title "自然数から自作整数への単射"

Introduction "
数の範囲を広げたとき、もとの異なる数が一つになっていないでしょうか。まず自然数 n を (n, 0) の類に送り、入力を区別できるか確かめます。
"

/-- 自然数から自作整数への単射。 -/
Statement : Function.Injective TextII.natToMyInt := by
  Hint "二つの自然数と、その像が等しいという仮定を取ります。"
  Hint (hidden := true) "入力例　`intro n m h`"
  intro n m h
  Hint (strict := true) "第6問で、二つの類の等式を組の関係に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`have hr := TextII.intRelOfMkEq ({n}, 0) ({m}, 0) {h}`"
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  Hint "各組の第二成分が 0 であることを使い、仮定を自然数の等式に読み替えます。"
  Hint (hidden := true) "入力例　`change {n} + 0 = 0 + {m} at {hr}`"
  change n + 0 = 0 + m at hr
  Hint "交差和から 0 の分を取り除き、もとの二数を比べます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.natToMyInt
NewTheorem TextII.sqrtCutNoSup

Conclusion "
### 証明を振り返る
(n, 0) と (m, 0) が同じ類なら n + 0 = 0 + m です。よって n = m で、自然数を自作の整数に送る写像は単射です。
"

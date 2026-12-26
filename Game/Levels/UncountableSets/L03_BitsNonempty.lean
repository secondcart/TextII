import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 3
Title "二値列全体は空でない"

Introduction "
二値列をすべて並べられると仮定する前に、第19回の列挙の定理に必要な条件をそろえます。

列全体が空でないことを示すには、何本の例があれば十分でしょうか。
"

/-- 二値列全体は空でない。 -/
Statement : Nonempty TextII.BitSeq := by
  Hint "これまでに登場した列のうち、一本を山括弧で包めば十分です。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.zeroSeq⟩`"
  exact ⟨TextII.zeroSeq⟩

NewDefinition TextII.BitSeq

Conclusion "
### 証明を振り返る
一本でも列を挙げれば `Nonempty TextII.BitSeq` を示せます。例えば第1問の列を使えます。第2問の列でも同じ役割を果たします。
"

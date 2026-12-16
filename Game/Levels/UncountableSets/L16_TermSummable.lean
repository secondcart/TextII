import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 16
Title "比較判定法で三進級数の収束を示す"

Introduction "
比較判定法を使います。収束する非負の級数で各項を上から押さえられれば、元の非負項級数も収束します。
"

/-- 比較判定法で三進級数の収束を示す。 -/
Statement (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  Hint (strict := true) "上から押さえる級数には、すでに収束を示した重みの級数を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.compareSeries TextII.weightSummable`"
  apply TextII.compareSeries TextII.weightSummable
  Hint (strict := true) "下側の条件には、すべての桁で項が非負であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.termNonneg {s}`"
  exact TextII.termNonneg s
  Hint (strict := true) "上側の条件は、直前に示した項ごとの比較です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.termLe {s}`"
  exact TextII.termLe s

NewTheorem TextII.compareSeries TextII.weightSummable TextII.termNonneg TextII.termLe

Conclusion "
### 紙の証明
三進符号の各項は 0 以上で、同じ番号の重み以下です。重みの級数は収束するので、比較判定法から、任意の列の三進級数が収束します。
"

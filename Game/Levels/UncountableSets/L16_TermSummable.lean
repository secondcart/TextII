import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 16
Title "比較判定法で三進級数の収束を示す"

Introduction "
列によって 0 が現れる位置は違います。どんな二値列でも、各項を足し続けて和が定まるでしょうか。

第12問で扱った級数と、各項の大きさを比べてください。
"

/-- 比較判定法で三進級数の収束を示す。 -/
Statement (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  Hint "上から押さえる級数には、すでに収束を示した重みの級数を選びます。"
  Hint (hidden := true) "入力例　`apply TextII.compareSeries TextII.weightSummable`"
  apply TextII.compareSeries TextII.weightSummable
  Hint "下側の条件には、すべての桁で項が非負であることを使います。"
  Hint (hidden := true) "入力例　`exact TextII.termNonneg {s}`"
  exact TextII.termNonneg s
  Hint "上側の条件は、直前に示した項ごとの比較です。"
  Hint (hidden := true) "入力例　`exact TextII.termLe {s}`"
  exact TextII.termLe s

NewTheorem TextII.compareSeries TextII.weightSummable TextII.termNonneg TextII.termLe

Conclusion "
### 紙の証明
各項は 0 以上で、同じ位置の重み以下です。重みの級数は収束するので、比較判定法により三進級数も収束します。
"

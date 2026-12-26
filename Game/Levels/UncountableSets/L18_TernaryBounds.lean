import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 18
Title "三進級数の値は 0 以上 1 以下"

Introduction "
第16問の収束に加えて、三進級数の値がどの区間に入るかまで言えるでしょうか。

`TextII.ternary s` は列 s の各項を足した実数です。第14・15問の評価と第17問の総和をつなげましょう。
"

/-- 三進級数の値は 0 以上 1 以下。 -/
Statement (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  Hint "元の級数と重みの級数はともに収束し、重みの総和は 1 です。和の上下を各項の比較に帰着します。"
  Hint (hidden := true) "入力例　`apply TextII.boundSeries (TextII.termSummable {s}) TextII.weightSummable TextII.weightSum`"
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  Hint "下端 0 は、一つ一つの項が非負だったことから従います。"
  Hint (hidden := true) "入力例　`exact TextII.termNonneg {s}`"
  exact TextII.termNonneg s
  Hint "上端 1 には、各項が対応する重み以下という評価を使います。"
  Hint (hidden := true) "入力例　`exact TextII.termLe {s}`"
  exact TextII.termLe s

NewDefinition TextII.ternary
NewTheorem TextII.boundSeries TextII.termSummable TextII.weightSum tsum_geometric_of_lt_one Summable.tsum_mul_left

Conclusion "
### 紙の証明
各項が非負なので和も非負です。さらに各項が重み以下なので、どちらの級数も収束することから、三進級数の値は重みの総和 1 以下です。
"

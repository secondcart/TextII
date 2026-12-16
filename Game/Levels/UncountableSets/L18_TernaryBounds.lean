import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 18
Title "三進級数の値は0以上1以下"

Introduction "
二値列 s の各項を足した数を `ternary s` とします。これが閉区間 [0,1] に入ることを、収束する二つの級数の比較から示します。
"

/-- 三進級数の値は0以上1以下。 -/
Statement (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  Hint (strict := true) "元の級数と重みの級数はともに収束し、重みの総和は 1 です。和の上下を各項の比較に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.boundSeries (TextII.termSummable {s}) TextII.weightSummable TextII.weightSum`"
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  Hint (strict := true) "下端 0 は、一つ一つの項が非負だったことから従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.termNonneg {s}`"
  exact TextII.termNonneg s
  Hint (strict := true) "上端 1 は、第 n 項が第 n の重み以下という評価から従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.termLe {s}`"
  exact TextII.termLe s

NewDefinition TextII.ternary
NewTheorem TextII.boundSeries TextII.termSummable TextII.weightSum

Conclusion "
### 紙の証明
三進級数と重みの級数は収束します。各項は 0 と対応する重みの間にあるので、和をとっても 0 以上、重みの和以下です。重みの和は 1 なので主張を得ます。
"

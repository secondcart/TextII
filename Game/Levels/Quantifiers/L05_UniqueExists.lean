import Game.Topics.Quantifiers

World "Quantifiers"
Level 5
Title "一意存在：2倍すると6になる実数"

Introduction "
∃! は条件を満たす対象がただ一つ存在するという意味です。候補3の存在性と、任意の解が3に等しいという一意性を示します。
"

/-- 一意存在：2倍すると6になる実数。表示された命題を証明してください。 -/
Statement : ∃! x : ℝ, 2 * x = 6 := by
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨3, ?_, ?_⟩` で候補3と、存在性・一意性の2つのゴールを用意します。"
  refine ⟨3, ?_, ?_⟩
  Hint "まず 2*3=6 を  で確認します。"
  Hint (hidden := true) "まず 2*3=6 を `norm_num` で確認します。"
  norm_num
  Hint "一意性のゴールです。 で任意の解 y とその条件を導入します。"
  Hint (hidden := true) "一意性のゴールです。`intro y hy` で任意の解 y とその条件を導入します。"
  intro y hy
  Hint "2*y=6 から y=3 が従います。。"
  Hint (hidden := true) "2*y=6 から y=3 が従います。`linarith`。"
  linarith

NewDefinition ExistsUnique

Conclusion "
一つの解を見つけるだけでは一意存在の証明になりません。すべての解がその候補に一致することも必要です。
"

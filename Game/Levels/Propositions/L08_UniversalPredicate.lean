import Game.Topics.Propositions

World "Propositions"
Level 8
Title "全称量化で変数を束縛する"

Introduction "
`∀ x : ℝ, SquareNonnegative x` はすべての実数 x について平方が非負だという命題です。x は `∀` の作用範囲内で束縛されています。
前のレベルでは変数が最初から仮定欄にありました。今回はゴールに `∀` があるので、まず任意の実数を受け取ります。
"

/-- 全称量化で変数を束縛する。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, SquareNonnegative x := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で任意の実数 x を仮定欄に導入します。"
  intro x
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold SquareNonnegative` で定義を展開します。"
  unfold SquareNonnegative
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact sq_nonneg {x}` でその実数の平方の非負性を示しましょう。"
  exact sq_nonneg x



Conclusion "
任意の実数 x を取ると、平方の非負性から 0 ≤ x² です。x の選び方に特別な条件がないため、全称命題が成立します。
`intro x` は、具体的な値を勝手に選ぶ操作ではありません。
"

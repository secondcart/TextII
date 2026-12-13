import Game.Topics.Quantifiers

World "Quantifiers"
Level 6
Title "制限付き全称量化：正の実数"

Introduction "
集合 {x : ℝ | 0 < x} は正の実数全体です。全称量化では集合への所属を仮定し、そのとき条件が成り立つことを示します。
"

/-- 制限付き全称量化：正の実数。表示された命題を証明してください。 -/
Statement : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  Hint "`intro x hx` で任意の実数 x と所属条件を導入します。"
  intro x hx
  Hint "所属条件の意味を明示します。`change 0 < {x} at {hx}`。"
  change 0 < x at hx
  Hint "正なら非負です。`exact le_of_lt {hx}`。"
  exact le_of_lt hx

NewTheorem le_of_lt

Conclusion "
全称量化で所属条件を仮定するのは、集合の外の対象について何も要求していないためです。
"

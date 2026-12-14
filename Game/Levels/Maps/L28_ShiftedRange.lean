import Game.Topics.Maps

World "Maps"
Level 28
Title "演習13.5-A：元の写像の像"

Introduction "f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。"

/-- 演習13.5-A：元の写像の像。表示された命題を証明してください。 -/
Statement : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の y を取ります。"
  intro y
  Hint "所属条件を展開します。"
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint "両方向を証明します。"
  constructor
  Hint "像に属すると仮定します。"
  intro hy
  Hint "入力を取り出します。"
  rcases hy with ⟨x, hx⟩
  Hint "平方の非負性を用意します。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "等式と非負性から y ≥ -1 を示します。"
  linarith
  Hint "逆方向では y ≥ -1 を仮定します。"
  intro hy
  Hint "`have hnonneg : 0 ≤ y + 1 := by linarith` で、平方根の中身が非負であることを示します。"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "平方根を証人にします。"
  refine ⟨Real.sqrt (y + 1), ?_⟩
  Hint "平方根の二乗を y+1 に書き換えます。"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  ring

NewTheorem TextII.mapCompId
NewDefinition TextII.shiftedSquare

Conclusion "像は −1 以上の実数全体です。"

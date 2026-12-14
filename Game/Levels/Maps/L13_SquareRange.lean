import Game.Topics.Maps

World "Maps"
Level 13
Title "平方写像の像は非負の実数全体"

Introduction "平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。"

/-- 平方写像の像は非負の実数全体。表示された命題を証明してください。 -/
Statement : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  Hint "集合の外延性を適用します。"
  apply Set.ext
  Hint "任意の実数 y を取ります。"
  intro y
  Hint "左辺を存在命題、右辺を非負条件に直します。"
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  Hint "同値の両方向を証明します。"
  constructor
  Hint "像への所属を仮定します。"
  intro hy
  Hint "値を与える入力 x を取り出します。"
  rcases hy with ⟨x, hx⟩
  Hint "平方の非負性を用意します。"
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "x² が y であることを使います。"
  rw [hx] at hnonneg
  Hint "非負性が得られました。"
  exact hnonneg
  Hint "逆方向では y の非負性を仮定します。"
  intro hy
  Hint "平方根を入力として選びます。"
  refine ⟨Real.sqrt y, ?_⟩
  Hint "非負実数の平方根を二乗すれば元に戻ります。"
  exact Real.sq_sqrt hy

NewTheorem Real.sq_sqrt

Conclusion "平方根という証人を選ぶことで、非負の実数は全て像に属すると分かります。"

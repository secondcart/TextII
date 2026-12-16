import Game.Topics.Maps

World "Maps"
Level 13
Title "平方写像の像は非負の実数全体"

Introduction "
平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。
"

/-- 平方写像の像は非負の実数全体。 -/
Statement : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  Hint (strict := true) "集合の外延性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の実数 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "左辺を存在命題、右辺を非負条件に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change (∃ x : ℝ, x ^ 2 = {y}) ↔ 0 ≤ {y}`"
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  Hint (strict := true) "同値を二方向に分けます。最初は `(∃ x, x ^ 2 = {y}) → 0 ≤ {y}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "値を与える入力 x を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。途中で使う `0 ≤ {x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  Hint (strict := true) "x² が {y} であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hx}] at {hnonneg}`"
  rw [hx] at hnonneg
  Hint (strict := true) "目標は `0 ≤ {y}` です。非負性が得られました。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hnonneg}`"
  exact hnonneg
  Hint (strict := true) "逆方向では {y} の非負性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "平方根を入力として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Real.sqrt {y}, ?_⟩`"
  refine ⟨Real.sqrt y, ?_⟩
  Hint (strict := true) "非負実数の平方根を二乗すれば元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Real.sq_sqrt {hy}`"
  exact Real.sq_sqrt hy

NewTheorem Real.sq_sqrt

Conclusion "
### 証明を振り返る
平方は常に非負です。逆に非負の実数 y には平方根があり、その平方は y です。両方向から像の範囲が決まりました。
"

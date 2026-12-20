import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 13
Title "平方写像の像は非負の実数全体"

Introduction "
実数を二乗して得られる値は、実数直線のどこまで広がるでしょうか。`Set.Ici (0 : ℝ)` は 0 以上の実数の集合です。出力がこの範囲を出ないことと、範囲内のどの値も得られることを分けて考えます。
"

/-- 平方写像の像は非負の実数全体。 -/
Statement : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  Hint "集合の外延性を使い、同じ出力が左右に入る条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "左辺を存在命題、右辺を非負条件に直します。"
  Hint (hidden := true) "入力例　`change (∃ x : ℝ, x ^ 2 = {y}) ↔ 0 ≤ {y}`"
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  Hint "同値を二方向に分けます。最初は `(∃ x, x ^ 2 = {y}) → 0 ≤ {y}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "値を与える入力 x を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "入力 {x} の符号を知らなくても、その二乗について必ず成り立つ不等式は何ですか。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "`{hx}` を使い、二乗について得た不等式を出力 {y} についての不等式に直しましょう。"
  Hint (hidden := true) "入力例　`rw [{hx}] at {hnonneg}`"
  rw [hx] at hnonneg
  Hint "目標は `0 ≤ {y}` です。非負性が得られました。"
  Hint (hidden := true) "入力例　`exact {hnonneg}`"
  exact hnonneg
  Hint "逆方向では {y} の非負性を仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "非負の実数 {y} が与えられました。二乗すると {y} になる入力の候補は何ですか。"
  Hint (hidden := true) "入力例　`refine ⟨Real.sqrt {y}, ?_⟩`"
  refine ⟨Real.sqrt y, ?_⟩
  Hint "選んだ入力を二乗すると元に戻ることを、{y} の非負性を使って確かめましょう。"
  Hint (hidden := true) "入力例　`exact Real.sq_sqrt {hy}`"
  exact Real.sq_sqrt hy

NewDefinition Real.sqrt
NewTheorem Real.sq_sqrt

Conclusion "
### 証明を振り返る
平方は常に非負です。逆に非負の実数 y には平方根があり、その平方は y です。両方向から像の範囲が決まりました。

### 紙で考える課題

実数を二乗する写像で、定義域を ℝ に固定し、終域を ℝ とする場合と [0, ∞) とする場合を比べましょう。実数として得られる値の範囲は変わりますか。像が終域全体になるのはどちらですか。
"

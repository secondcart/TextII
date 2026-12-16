import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 47
Title "有理数の切断：下方閉性"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

二つの元と仮定を取ります。
"

/-- 有理数の切断：下方閉性。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  Hint (strict := true) "二つの元と仮定を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx y hy`"
  intro x hx y hy
  Hint (strict := true) "目標は `{y} ∈ TextII.rationalCut {r}` です。不等式の推移性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact lt_trans {hy} {hx}`"
  exact lt_trans hy hx

NewTheorem TextII.rationalCutProper lt_trans

Conclusion "
### 証明を振り返る
x < r かつ y < x なら y < r です。切断の中の点からさらに小さい有理数へ移っても、切断の中に残ります。
"

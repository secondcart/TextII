import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 47
Title "有理数の切断：下方閉性"

Introduction "
一度境界の左側に入ったら、さらに左へ進んで集合の外に出ることはあるでしょうか。この性質を下方閉性と呼びます。
"

/-- 有理数の切断：下方閉性。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  Hint "集合の元と、その元より小さい有理数を、それぞれの条件と一緒に取ります。"
  Hint (hidden := true) "入力例　`intro x hx y hy`"
  intro x hx y hy
  Hint "小さいほうから順に二つの不等式をつなぎ、境界との大小に直します。"
  Hint (hidden := true) "入力例　`exact lt_trans {hy} {hx}`"
  exact lt_trans hy hx

NewTheorem TextII.rationalCutProper lt_trans

Conclusion "
### 証明を振り返る
y < x かつ x < r なら、不等号の推移性から y < r です。したがって y も同じ集合に入ります。
"

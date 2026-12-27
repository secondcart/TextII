import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 54
Title "√2 の切断の下方閉性"

Introduction "
第47問では不等式をつなぐだけで下方閉性が示せました。平方を使う今回、より小さい数 y の符号を先に調べるのはなぜでしょうか。
"

/-- √2 の切断の下方閉性。 -/
Statement : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  Hint "集合の元と、それより小さい数を仮定とともに取ります。"
  Hint (hidden := true) "入力例　`intro x hx y hy`"
  intro x hx y hy
  Hint "大きい数の所属を二つの条件の選言に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut] at {hx}`"
  rw [TextII.mem_sqrtCut] at hx
  Hint "小さい数の所属も同じ形に直して比べます。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "小さい数が非正なら平方の比較は不要です。この大小関係で場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {y} ≤ 0`"
  by_cases h : y ≤ 0
  Hint "非正であるという仮定を、そのまま選言の左に入れます。"
  Hint (hidden := true) "入力例　`exact Or.inl {h}`"
  exact Or.inl h
  Hint "残る場合には、平方が 2 未満であることを目指します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint (strict := true) "小さい数が正なら、それより大きい数も正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hx0 : 0 < {x} := by linarith`"
  have hx0 : 0 < x := by linarith
  Hint (strict := true) "大きい数について左の条件を除き、平方についての不等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := {hx}.resolve_left (not_le_of_gt {hx0})`"
  have hs := hx.resolve_left (not_le_of_gt hx0)
  Hint "平方の差を二つの正の数の積として評価し、平方の大小をつなぎます。"
  Hint (hidden := true) "入力例　`nlinarith [mul_pos (show 0 < {x} - {y} by linarith) (show 0 < {x} + {y} by linarith)]`"
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

NewTheorem TextII.sqrtCutProper

Conclusion "
### 紙の証明
x が切断に入り y < x とします。y ≤ 0 なら y は入ります。0 < y なら x も正なので x² < 2 です。(x − y)(x + y) > 0 より y² < x² < 2 となり、この場合も y は入ります。
"

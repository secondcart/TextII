import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 46
Title "有理数の切断：全体ではない"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 有理数の切断：全体ではない。 -/
Statement (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  Hint (strict := true) "境目自身を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{r}, ?_⟩`"
  refine ⟨r, ?_⟩
  Hint (strict := true) "厳密な不等式は反射的ではありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact lt_irrefl {r}`"
  exact lt_irrefl r

NewTheorem TextII.rationalCutNonempty

Conclusion "
### 証明を振り返る
r より小さい有理数を集めると、境界の r 自身は入りません。この一点が、切断が有理数全体でないことの証人です。
"

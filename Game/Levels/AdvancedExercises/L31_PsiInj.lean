import Game.Doc.Support
import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 31
Title "実数から無限0–1列への単射"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

全順序の三分律を利用して単射性を示します。
"

/-- 実数から無限0–1列への単射。 -/
Statement : Function.Injective TextII.psi := by
  Hint (strict := true) "二つの列が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y h`"
  intro x y h
  Hint (strict := true) "実数の大小について三通りに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases lt_trichotomy {x} {y} with hlt | heq | hgt`"
  rcases lt_trichotomy x y with hlt | heq | hgt
  Hint (strict := true) "小さい場合は直前の定理に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.psiNeOfLt {hlt} {h})`"
  exact False.elim (TextII.psiNeOfLt hlt h)
  Hint (strict := true) "等しい場合は結論そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq
  Hint (strict := true) "逆の大小関係でも矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.psiNeOfLt {hgt} {h}.symm)`"
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

NewTheorem TextII.psiNeOfLt lt_trichotomy

Conclusion "
### 証明を振り返る
実数が異なれば、大小のどちらの向きでも二つの列が異なることを示せます。したがって比較結果が全成分で一致すれば、元の実数も一致します。
"

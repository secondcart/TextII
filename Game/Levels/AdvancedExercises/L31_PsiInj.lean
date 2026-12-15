import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 31
Title "実数から無限0–1列への単射"

Introduction "全順序の三分律を利用して単射性を示します。"

/-- 実数から無限0–1列への単射。 -/
Statement : Function.Injective TextII.psi := by
  Hint "二つの列が等しいと仮定します。"
  intro x y h
  Hint "実数の大小について三通りに分けます。"
  rcases lt_trichotomy x y with hlt | heq | hgt
  Hint "小さい場合は直前の定理に矛盾します。"
  exact False.elim (TextII.psiNeOfLt hlt h)
  Hint "等しい場合は結論そのものです。"
  exact heq
  Hint "逆の大小関係でも矛盾します。"
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

NewTheorem TextII.psiNeOfLt

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"

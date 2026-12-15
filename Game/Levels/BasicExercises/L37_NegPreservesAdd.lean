import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 37
Title "演習28.11-C：符号反転は加法を保つ"

Introduction "加法を保つことを証明します。逆写像も同じ写像なので加法を保ちます。"

/-- 演習28.11-C：符号反転は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.negEquiv := by
  Hint "二つの整数を取ります。"
  intro m n
  Hint "符号反転の定義を展開します。"
  change -(m + n) = -m + -n
  Hint "整数の演算の性質を使います。"
  ring

NewTheorem TextII.negEquivBijective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"

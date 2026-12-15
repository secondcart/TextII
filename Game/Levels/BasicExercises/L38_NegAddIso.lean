import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 38
Title "演習28.11-D：符号反転による加法同型"

Introduction "Equiv と加法保存から AddEquiv を構成しました。"

/-- 演習28.11-D：符号反転による加法同型。 -/
Statement (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  Hint "加法同型の加法保存を取り出します。"
  exact TextII.negAddEquiv.map_add m n

NewDefinition TextII.negAddEquiv
NewTheorem TextII.negPreservesAdd

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"

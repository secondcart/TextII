import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 38
Title "演習28.11-D：符号反転による加法同型"

Introduction "Equiv と加法保存から AddEquiv を構成しました。"

/-- 演習28.11-D：符号反転による加法同型。 -/
Statement (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  Hint "加法同型の加法保存を取り出します。"
  Hint (hidden := true) "入力例：`exact TextII.negAddEquiv.map_add m n`。変数名は画面に合わせてください。"
  exact TextII.negAddEquiv.map_add m n

NewDefinition TextII.negAddEquiv
NewTheorem TextII.negPreservesAdd

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 加法同型の加法保存を取り出します。 Lean：`exact TextII.negAddEquiv.map_add m n`"

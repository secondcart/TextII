import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 29
Title "演習28.7-C：具体的な符号化による可算性"

Introduction "可算性には自然数への単射で十分です。この符号化の全射性までは証明しません。"

/-- 演習28.7-C：具体的な符号化による可算性。 -/
Statement : Countable (List Bool) := by
  Hint "自然数への単射から定義域の可算性を得ます。"
  Hint (hidden := true) "入力例：`exact TextII.binaryCodeInj.countable`。変数名は画面に合わせてください。"
  exact TextII.binaryCodeInj.countable

NewTheorem TextII.binaryCodeInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 自然数への単射から定義域の可算性を得ます。 Lean：`exact TextII.binaryCodeInj.countable`"

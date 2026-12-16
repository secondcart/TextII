import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 22
Title "演習28.7-B：有限0–1列全体は可算"

Introduction "Sigma は長さによって第二成分の型が変化する依存和型です。数学的には可算個の有限集合の非交和です。"

/-- 演習28.7-B：有限0–1列全体は可算。 -/
Statement : Countable TextII.BinaryWords := by
  Hint "長さの可算性と各長さの有限性から、依存和型の可算性を得ます。"
  Hint (hidden := true) "入力例：`infer_instance`。変数名は画面に合わせてください。"
  infer_instance

NewDefinition TextII.BinaryWords
NewTheorem TextII.fixedLengthFinite

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 長さの可算性と各長さの有限性から、依存和型の可算性を得ます。 Lean：`infer_instance`"

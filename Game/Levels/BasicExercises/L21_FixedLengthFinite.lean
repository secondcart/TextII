import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 21
Title "演習28.7-A：長さを固定すると有限"

Introduction "長さ0の列も一つ存在します。各位置には二つの値を選ぶことができます。"

/-- 演習28.7-A：長さを固定すると有限。 -/
Statement (n : ℕ) : Finite (Fin n → Bool) := by
  Hint "有限型から有限型への写像の有限性を利用します。"
  Hint (hidden := true) "入力例：`infer_instance`。変数名は画面に合わせてください。"
  infer_instance

NewTheorem TextII.parityBijective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 有限型から有限型への写像の有限性を利用します。 Lean：`infer_instance`"

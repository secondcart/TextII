import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 21
Title "演習28.7-A：長さを固定すると有限"

Introduction "長さ0の列も一つ存在します。各位置には二つの値を選ぶことができます。"

/-- 演習28.7-A：長さを固定すると有限。 -/
Statement (n : ℕ) : Finite (Fin n → Bool) := by
  Hint "有限型から有限型への写像の有限性を利用します。"
  infer_instance

NewTheorem TextII.parityBijective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"

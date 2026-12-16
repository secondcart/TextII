import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 20
Title "演習28.6-E：具体的な全単射"

Introduction "これで教科書の奇数・偶数への対応が全単射であることが示せました。"

/-- 演習28.6-E：具体的な全単射。 -/
Statement : Function.Bijective TextII.parityMap := by
  Hint "単射性と全射性を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.parityInj, TextII.paritySurj⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

NewTheorem TextII.paritySurj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 単射性と全射性を組み合わせます。 Lean：`exact ⟨TextII.parityInj, TextII.paritySurj⟩`"

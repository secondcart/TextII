import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 50
Title "演習26.3(5)-A：2未満の集合に最大元がない"

Introduction "演習26.3(5)-A：2未満の集合に最大元がない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(5)-A：2未満の集合に最大元がない。 -/
Statement : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  Hint "一般の有理数の切断の結果を使います。"
  Hint (hidden := true) "入力例：`exact TextII.rationalCutLarger 2`。変数名は画面に合わせてください。"
  exact TextII.rationalCutLarger 2

NewTheorem TextII.rationalCutIsCut

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一般の有理数の切断の結果を使います。 Lean：`exact TextII.rationalCutLarger 2`"

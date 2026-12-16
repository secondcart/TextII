import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 18
Title "分母の非零条件"

Introduction "分母の非零条件。定義と既習の定理を一つずつ使いましょう。"

/-- 分母の非零条件。 -/
Statement (p : TextII.RatPair) : p.2.val ≠ 0 := by
  Hint "部分型に含まれる証明を取り出します。"
  Hint (hidden := true) "入力例：`exact p.2.property`。変数名は画面に合わせてください。"
  exact p.2.property

NewDefinition TextII.RatPair
NewTheorem TextII.intNegMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 部分型に含まれる証明を取り出します。 Lean：`exact p.2.property`"

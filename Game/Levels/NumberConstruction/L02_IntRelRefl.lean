import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 2
Title "整数の関係：反射性"

Introduction "整数の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の関係：反射性。 -/
Statement (p : TextII.IntPair) : TextII.intRel p p := by
  Hint "定義を展開します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff]`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff]
  Hint "加法の交換法則です。"
  Hint (hidden := true) "入力例：`exact Nat.add_comm p.1 p.2`。変数名は画面に合わせてください。"
  exact Nat.add_comm p.1 p.2

NewDefinition TextII.IntPair
NewTheorem TextII.intPairExample

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 同値の補題で関係を等式に書き換える。 定義を展開します。 Lean：`rw [TextII.intRel_iff]`\n2. 得られた証明を現在の結論に適用する。 加法の交換法則です。 Lean：`exact Nat.add_comm p.1 p.2`"

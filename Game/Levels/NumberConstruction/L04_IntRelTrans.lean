import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 4
Title "整数の関係：推移性"

Introduction "中間の代表元の成分を消去することで推移性を示します。整数の引き算はまだ使いません。"

/-- 整数の関係：推移性。 -/
Statement (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  Hint "第一の等式を展開します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff] at hpq`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff] at hpq
  Hint "第二の等式を展開します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff] at hqr`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff] at hqr
  Hint "目標の等式を明示します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff]`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff]
  Hint "共通の項を消去します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intRelSymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 同値の補題で関係を等式に書き換える。 第一の等式を展開します。 Lean：`rw [TextII.intRel_iff] at hpq`\n2. 同値の補題で関係を等式に書き換える。 第二の等式を展開します。 Lean：`rw [TextII.intRel_iff] at hqr`\n3. 同値の補題で関係を等式に書き換える。 目標の等式を明示します。 Lean：`rw [TextII.intRel_iff]`\n4. 整数・自然数の線形算術を確認する。 共通の項を消去します。 Lean：`omega`"

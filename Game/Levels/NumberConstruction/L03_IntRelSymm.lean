import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 3
Title "整数の関係：対称性"

Introduction "整数の関係：対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の関係：対称性。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  Hint "仮定を交差和の等式にします。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff] at h`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff] at h
  Hint "目標の交差和も明示します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRel_iff]`。変数名は画面に合わせてください。"
  rw [TextII.intRel_iff]
  Hint "線形算術で等号を得ます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intRelRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 同値の補題で関係を等式に書き換える。 仮定を交差和の等式にします。 Lean：`rw [TextII.intRel_iff] at h`\n2. 同値の補題で関係を等式に書き換える。 目標の交差和も明示します。 Lean：`rw [TextII.intRel_iff]`\n3. 整数・自然数の線形算術を確認する。 線形算術で等号を得ます。 Lean：`omega`"

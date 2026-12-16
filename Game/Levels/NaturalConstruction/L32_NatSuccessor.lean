import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 32
Title "教材用モデル：後者の所属条件"

Introduction "教材用モデル：後者の所属条件。仮定と証明目標を確認しましょう。"

/-- 教材用モデル：後者の所属条件。 -/
Statement : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  Hint "任意の自然数 x と y を取ります。"
  Hint (hidden := true) "入力例：`intro x y`。変数名は画面に合わせてください。"
  intro x y
  Hint "所属条件を大小関係で表します。"
  Hint (hidden := true) "入力例：`change y < Nat.succ x ↔ y < x ∨ y = x`。変数名は画面に合わせてください。"
  change y < Nat.succ x ↔ y < x ∨ y = x
  Hint "自然数の順序に関する同値を証明します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.natEmpty

Conclusion "教材用モデル：後者の所属条件を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の自然数 x と y を取ります。 Lean：`intro x y`\n2. 定義上等しい具体的な式に読み替える。 所属条件を大小関係で表します。 Lean：`change y < Nat.succ x ↔ y < x ∨ y = x`\n3. 整数・自然数の線形算術を確認する。 自然数の順序に関する同値を証明します。 Lean：`omega`"

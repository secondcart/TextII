import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 32
Title "教材用モデル：後者の所属条件"

Introduction "教材用モデル：後者の所属条件。仮定と証明目標を確認しましょう。"

/-- 教材用モデル：後者の所属条件。 -/
Statement : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  Hint "任意の自然数 x と y を取ります。"
  intro x y
  Hint "所属条件を大小関係で表します。"
  change y < Nat.succ x ↔ y < x ∨ y = x
  Hint "自然数の順序に関する同値を証明します。"
  omega

NewTheorem TextII.natEmpty

Conclusion "教材用モデル：後者の所属条件を証明できました。"

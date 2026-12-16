import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 40
Title "再帰による加法：後者を加える"

Introduction "再帰による加法：後者を加える。仮定と証明目標を確認しましょう。"

/-- 再帰による加法：後者を加える。 -/
Statement (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  Hint "第二引数が後者の場合の定義を使います。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.addRecZero

Conclusion "再帰による加法：後者を加えるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 第二引数が後者の場合の定義を使います。 Lean：`rfl`"

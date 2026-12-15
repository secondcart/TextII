import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 40
Title "再帰による加法：後者を加える"

Introduction "再帰による加法：後者を加える。仮定と証明目標を確認しましょう。"

/-- 再帰による加法：後者を加える。 -/
Statement (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  Hint "第二引数が後者の場合の定義を使います。"
  rfl

NewTheorem TextII.addRecZero

Conclusion "再帰による加法：後者を加えるを証明できました。"

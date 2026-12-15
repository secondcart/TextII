import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 42
Title "自作の加法と通常の加法：基底段階"

Introduction "自作の加法と通常の加法：基底段階。仮定と証明目標を確認しましょう。"

/-- 自作の加法と通常の加法：基底段階。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  Hint "双方の0に関する規則を利用します。"
  rw [TextII.addRecZero, Nat.add_zero]

NewTheorem TextII.twoPlusTwo

Conclusion "自作の加法と通常の加法：基底段階を証明できました。"

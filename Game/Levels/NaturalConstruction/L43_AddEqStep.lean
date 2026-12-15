import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 43
Title "自作の加法と通常の加法：帰納段階"

Introduction "自作の加法と通常の加法：帰納段階。仮定と証明目標を確認しましょう。"

/-- 自作の加法と通常の加法：帰納段階。 -/
Statement (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  Hint "双方の後者に関する再帰規則と帰納法の仮定を使います。"
  rw [TextII.addRecSucc, Nat.add_succ, ih]

NewTheorem TextII.addRecEqZero

Conclusion "自作の加法と通常の加法：帰納段階を証明できました。"

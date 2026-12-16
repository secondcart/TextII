import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 43
Title "自作の加法と通常の加法：帰納段階"

Introduction "自作の加法と通常の加法：帰納段階。仮定と証明目標を確認しましょう。"

/-- 自作の加法と通常の加法：帰納段階。 -/
Statement (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  Hint "双方の後者に関する再帰規則と帰納法の仮定を使います。"
  Hint (hidden := true) "入力例：`rw [TextII.addRecSucc, Nat.add_succ, ih]`。変数名は画面に合わせてください。"
  rw [TextII.addRecSucc, Nat.add_succ, ih]

NewTheorem TextII.addRecEqZero

Conclusion "自作の加法と通常の加法：帰納段階を証明できました。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 双方の後者に関する再帰規則と帰納法の仮定を使います。 Lean：`rw [TextII.addRecSucc, Nat.add_succ, ih]`"

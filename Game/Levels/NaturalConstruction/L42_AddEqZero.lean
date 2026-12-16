import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 42
Title "自作の加法と通常の加法：基底段階"

Introduction "自作の加法と通常の加法：基底段階。仮定と証明目標を確認しましょう。"

/-- 自作の加法と通常の加法：基底段階。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  Hint "双方の0に関する規則を利用します。"
  Hint (hidden := true) "入力例：`rw [TextII.addRecZero, Nat.add_zero]`。変数名は画面に合わせてください。"
  rw [TextII.addRecZero, Nat.add_zero]

NewTheorem TextII.twoPlusTwo

Conclusion "自作の加法と通常の加法：基底段階を証明できました。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 双方の0に関する規則を利用します。 Lean：`rw [TextII.addRecZero, Nat.add_zero]`"

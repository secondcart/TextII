import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 19
Title "三角数の公式：帰納段階"

Introduction "
三角数の公式を 2 倍した形で考えます。n までの和に次の項を足したとき、帰納法の仮定を使える部分はどこに現れますか。
"

/-- 三角数の公式：帰納段階。 -/
Statement (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  Hint "三角数の再帰定義を一段だけ展開します。"
  Hint (hidden := true) "入力例　`rw [TextII.tri]`"
  rw [TextII.tri]
  Hint (strict := true) "分配法則で帰納法の仮定が現れる形にします。"
  Hint (hidden := true) (strict := true) "入力例　`have h : 2 * (TextII.tri {n} + ({n} + 1)) = 2 * TextII.tri {n} + 2 * ({n} + 1) := by ring`"
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  Hint "帰納法の仮定を用います。"
  Hint (hidden := true) "入力例　`rw [{h}, {ih}]`"
  rw [h, ih]
  Hint "残りは多項式の等式です。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
`T(n + 1) = T(n) + (n + 1)` を 2 倍して分配します。`2T(n)` を `n(n + 1)` に替えると、全体は `(n + 1)(n + 2)` になります。
"

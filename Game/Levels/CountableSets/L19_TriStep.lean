import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 19
Title "三角数の公式：帰納段階"

Introduction "
三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

途中で `2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1)` が分かると、どの条件に使えるでしょうか。
"

/-- 三角数の公式：帰納段階。 -/
Statement (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  Hint (strict := true) "三角数の再帰定義を一段だけ展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.tri]`"
  rw [TextII.tri]
  Hint (strict := true) "分配法則で帰納法の仮定が現れる形にします。"
  Hint (hidden := true) (strict := true) "入力例　`have h : 2 * (TextII.tri {n} + ({n} + 1)) = 2 * TextII.tri {n} + 2 * ({n} + 1) := by ring`"
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  Hint (strict := true) "帰納法の仮定を用います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}, {ih}]`"
  rw [h, ih]
  Hint (strict := true) "残りは多項式の等式です。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
次の三角数は直前の値に n + 1 を足した数です。2 倍して帰納仮定を使うと n(n + 1) + 2(n + 1) が (n + 1)(n + 2) にまとまります。
"

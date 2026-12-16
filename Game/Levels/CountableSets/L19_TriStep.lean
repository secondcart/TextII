import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 19
Title "三角数の公式：帰納段階"

Introduction "三角数の公式：帰納段階。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の公式：帰納段階。 -/
Statement (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  Hint "三角数の再帰定義を一段だけ展開します。"
  Hint (hidden := true) "入力例：`change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)`。変数名は画面に合わせてください。"
  change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)
  Hint (strict := true) "分配法則で帰納法の仮定が現れる形にします。"
  Hint (hidden := true) "入力例：`have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring`。変数名は画面に合わせてください。"
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  Hint "帰納法の仮定を用います。"
  Hint (hidden := true) "入力例：`rw [h, ih]`。変数名は画面に合わせてください。"
  rw [h, ih]
  Hint "残りは多項式の等式です。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 三角数の再帰定義を一段だけ展開します。 Lean：`change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)`\n2. 後で利用する中間結果を証明する。 分配法則で帰納法の仮定が現れる形にします。 Lean：`have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring`\n3. 等式または同値を用いて書き換える。 帰納法の仮定を用います。 Lean：`rw [h, ih]`\n4. 環の演算規則で多項式の等式を確認する。 残りは多項式の等式です。 Lean：`ring`"

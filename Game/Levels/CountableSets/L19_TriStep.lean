import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 19
Title "三角数の公式：帰納段階"

Introduction "三角数の公式：帰納段階。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の公式：帰納段階。 -/
Statement (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  Hint "三角数の再帰定義を一段だけ展開します。"
  change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)
  Hint "分配法則で帰納法の仮定が現れる形にします。"
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  Hint "帰納法の仮定を用います。"
  rw [h, ih]
  Hint "残りは多項式の等式です。"
  ring


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"

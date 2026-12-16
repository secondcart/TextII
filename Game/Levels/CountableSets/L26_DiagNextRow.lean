import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 26
Title "全射性の準備：次の対角線へ"

Introduction "全射性の準備：次の対角線へ。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性の準備：次の対角線へ。 -/
Statement (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  Hint "現在の番号の式を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + 0) + a = k at h`。変数名は画面に合わせてください。"
  change TextII.tri (a + 0) + a = k at h
  Hint "次の対角線の最初の組を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (0 + (a + 1)) + 0 = k + 1`。変数名は画面に合わせてください。"
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  Hint "0との加法だけを簡約します。"
  Hint (hidden := true) "入力例：`simp only [Nat.add_zero, Nat.zero_add] at h ⊢`。変数名は画面に合わせてください。"
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  Hint "三角数の再帰定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri a + (a + 1) = k + 1`。変数名は画面に合わせてください。"
  change TextII.tri a + (a + 1) = k + 1
  Hint "現在の番号より1大きいことを確認します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.diagInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 現在の番号の式を展開します。 Lean：`change TextII.tri (a + 0) + a = k at h`\n2. 定義上等しい具体的な式に読み替える。 次の対角線の最初の組を展開します。 Lean：`change TextII.tri (0 + (a + 1)) + 0 = k + 1`\n3. 指定された規則で式を簡約する。 0との加法だけを簡約します。 Lean：`simp only [Nat.add_zero, Nat.zero_add] at h ⊢`\n4. 定義上等しい具体的な式に読み替える。 三角数の再帰定義を展開します。 Lean：`change TextII.tri a + (a + 1) = k + 1`\n5. 整数・自然数の線形算術を確認する。 現在の番号より1大きいことを確認します。 Lean：`omega`"

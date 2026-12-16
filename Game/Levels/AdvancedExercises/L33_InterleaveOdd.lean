import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 33
Title "奇数添字から第二の列を復元する"

Introduction "第二の列は奇数添字から復元します。"

/-- 奇数添字から第二の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  Hint (strict := true) "奇数の余りを計算します。"
  Hint (hidden := true) "入力例：`have hm : (2 * n + 1) % 2 = 1 := by omega`。変数名は画面に合わせてください。"
  have hm : (2 * n + 1) % 2 = 1 := by omega
  Hint (strict := true) "自然数の除法では余りを切り捨てます。"
  Hint (hidden := true) "入力例：`have hd : (2 * n + 1) / 2 = n := by omega`。変数名は画面に合わせてください。"
  have hd : (2 * n + 1) / 2 = n := by omega
  Hint "交互配置の定義を整理します。"
  Hint (hidden := true) "入力例：`simp [TextII.interleave, hm, hd]`。変数名は画面に合わせてください。"
  simp [TextII.interleave, hm, hd]

NewTheorem TextII.interleaveEven

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 奇数の余りを計算します。 Lean：`have hm : (2 * n + 1) % 2 = 1 := by omega`\n2. 後で利用する中間結果を証明する。 自然数の除法では余りを切り捨てます。 Lean：`have hd : (2 * n + 1) / 2 = n := by omega`\n3. 指定された規則で式を簡約する。 交互配置の定義を整理します。 Lean：`simp [TextII.interleave, hm, hd]`"

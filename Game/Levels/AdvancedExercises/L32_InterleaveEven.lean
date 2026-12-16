import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 32
Title "偶数添字から第一の列を復元する"

Introduction "Leanの添字は0から始まるので第一の列は偶数添字です。"

/-- 偶数添字から第一の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  Hint (strict := true) "偶数の余りを計算します。"
  Hint (hidden := true) "入力例：`have hm : (2 * n) % 2 = 0 := by omega`。変数名は画面に合わせてください。"
  have hm : (2 * n) % 2 = 0 := by omega
  Hint (strict := true) "2で割った商を計算します。"
  Hint (hidden := true) "入力例：`have hd : (2 * n) / 2 = n := by omega`。変数名は画面に合わせてください。"
  have hd : (2 * n) / 2 = n := by omega
  Hint "交互配置の定義と二つの等式を使います。"
  Hint (hidden := true) "入力例：`simp [TextII.interleave, hm, hd]`。変数名は画面に合わせてください。"
  simp [TextII.interleave, hm, hd]

NewDefinition TextII.interleave
NewTheorem TextII.psiInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 偶数の余りを計算します。 Lean：`have hm : (2 * n) % 2 = 0 := by omega`\n2. 後で利用する中間結果を証明する。 2で割った商を計算します。 Lean：`have hd : (2 * n) / 2 = n := by omega`\n3. 指定された規則で式を簡約する。 交互配置の定義と二つの等式を使います。 Lean：`simp [TextII.interleave, hm, hd]`"

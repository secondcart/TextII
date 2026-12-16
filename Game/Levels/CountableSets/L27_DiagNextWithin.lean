import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 27
Title "全射性の準備：同じ対角線を進む"

Introduction "全射性の準備：同じ対角線を進む。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性の準備：同じ対角線を進む。 -/
Statement (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  Hint "現在の番号の式を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + (b + 1)) + a = k at h`。変数名は画面に合わせてください。"
  change TextII.tri (a + (b + 1)) + a = k at h
  Hint "次の組の番号の式を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + 1 + b) + (a + 1) = k + 1`。変数名は画面に合わせてください。"
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  Hint (strict := true) "対角線の和は変わりません。"
  Hint (hidden := true) "入力例：`have hs : a + 1 + b = a + (b + 1) := by omega`。変数名は画面に合わせてください。"
  have hs : a + 1 + b = a + (b + 1) := by omega
  Hint "三角数の引数を共通にします。"
  Hint (hidden := true) "入力例：`rw [hs]`。変数名は画面に合わせてください。"
  rw [hs]
  Hint "第一成分が1増えたので番号も1増えます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.diagNextRow

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 現在の番号の式を展開します。 Lean：`change TextII.tri (a + (b + 1)) + a = k at h`\n2. 定義上等しい具体的な式に読み替える。 次の組の番号の式を展開します。 Lean：`change TextII.tri (a + 1 + b) + (a + 1) = k + 1`\n3. 後で利用する中間結果を証明する。 対角線の和は変わりません。 Lean：`have hs : a + 1 + b = a + (b + 1) := by omega`\n4. 等式または同値を用いて書き換える。 三角数の引数を共通にします。 Lean：`rw [hs]`\n5. 整数・自然数の線形算術を確認する。 第一成分が1増えたので番号も1増えます。 Lean：`omega`"

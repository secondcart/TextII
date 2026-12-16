import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 15
Title "演習28.6-B：番号から元の自然数とビットが決まる"

Introduction "単射性の算術的な核心を取り出します。自然数の引き算は切り詰められるので、正値性が重要です。"

/-- 演習28.6-B：番号から元の自然数とビットが決まる。 -/
Statement (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  Hint "ビットの四通りの場合分けを行います。"
  Hint (hidden := true) "入力例：`cases b <;> cases c`。変数名は画面に合わせてください。"
  cases b <;> cases c
  Hint "両方がfalseの場合です。"
  Hint (hidden := true) "入力例：`change 2 * n - 1 = 2 * m - 1 at h`。変数名は画面に合わせてください。"
  change 2 * n - 1 = 2 * m - 1 at h
  Hint "自然数の等号とビットの等号を示します。"
  Hint (hidden := true) "入力例：`exact ⟨by omega, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨by omega, rfl⟩
  Hint "falseとtrueの場合です。"
  Hint (hidden := true) "入力例：`change 2 * n - 1 = 2 * m at h`。変数名は画面に合わせてください。"
  change 2 * n - 1 = 2 * m at h
  Hint "正値性と偶奇により矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "trueとfalseの場合です。"
  Hint (hidden := true) "入力例：`change 2 * n = 2 * m - 1 at h`。変数名は画面に合わせてください。"
  change 2 * n = 2 * m - 1 at h
  Hint "偶奇により矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "両方がtrueの場合です。"
  Hint (hidden := true) "入力例：`change 2 * n = 2 * m at h`。変数名は画面に合わせてください。"
  change 2 * n = 2 * m at h
  Hint "自然数とビットが一致します。"
  Hint (hidden := true) "入力例：`exact ⟨by omega, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨by omega, rfl⟩

NewTheorem TextII.parityMapValues

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 ビットの四通りの場合分けを行います。 Lean：`cases b <;> cases c`\n2. 定義上等しい具体的な式に読み替える。 両方がfalseの場合です。 Lean：`change 2 * n - 1 = 2 * m - 1 at h`\n3. 得られた証明を現在の結論に適用する。 自然数の等号とビットの等号を示します。 Lean：`exact ⟨by omega, rfl⟩`\n4. 定義上等しい具体的な式に読み替える。 falseとtrueの場合です。 Lean：`change 2 * n - 1 = 2 * m at h`\n5. 整数・自然数の線形算術を確認する。 正値性と偶奇により矛盾します。 Lean：`omega`\n6. 定義上等しい具体的な式に読み替える。 trueとfalseの場合です。 Lean：`change 2 * n = 2 * m - 1 at h`\n7. 整数・自然数の線形算術を確認する。 偶奇により矛盾します。 Lean：`omega`\n8. 定義上等しい具体的な式に読み替える。 両方がtrueの場合です。 Lean：`change 2 * n = 2 * m at h`\n9. 得られた証明を現在の結論に適用する。 自然数とビットが一致します。 Lean：`exact ⟨by omega, rfl⟩`"

import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 15
Title "演習28.6-B：番号から元の自然数とビットが決まる"

Introduction "単射性の算術的な核心を取り出します。自然数の引き算は切り詰められるので、正値性が重要です。"

/-- 演習28.6-B：番号から元の自然数とビットが決まる。 -/
Statement (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  Hint "ビットの四通りの場合分けを行います。"
  cases b <;> cases c
  Hint "両方がfalseの場合です。"
  change 2 * n - 1 = 2 * m - 1 at h
  Hint "自然数の等号とビットの等号を示します。"
  exact ⟨by omega, rfl⟩
  Hint "falseとtrueの場合です。"
  change 2 * n - 1 = 2 * m at h
  Hint "正値性と偶奇により矛盾します。"
  omega
  Hint "trueとfalseの場合です。"
  change 2 * n = 2 * m - 1 at h
  Hint "偶奇により矛盾します。"
  omega
  Hint "両方がtrueの場合です。"
  change 2 * n = 2 * m at h
  Hint "自然数とビットが一致します。"
  exact ⟨by omega, rfl⟩

NewTheorem TextII.parityMapValues

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"

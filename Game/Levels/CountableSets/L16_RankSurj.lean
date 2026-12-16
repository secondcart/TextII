import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 16
Title "整数の番号付けは全射"

Introduction "整数の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号付けは全射。 -/
Statement : Function.Surjective TextII.intRank := by
  Hint "任意の自然数の番号を取ります。"
  Hint (hidden := true) "入力例：`intro k`。変数名は画面に合わせてください。"
  intro k
  Hint (strict := true) "偶数と奇数に分けます。"
  Hint (hidden := true) "入力例：`by_cases hk : k % 2 = 0`。変数名は画面に合わせてください。"
  by_cases hk : k % 2 = 0
  Hint "偶数には非正整数を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩`。変数名は画面に合わせてください。"
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  Hint "奇数には正整数を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩`。変数名は画面に合わせてください。"
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

NewTheorem TextII.intRankOdd

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の自然数の番号を取ります。 Lean：`intro k`\n2. 命題の真偽で場合分けする。 偶数と奇数に分けます。 Lean：`by_cases hk : k % 2 = 0`\n3. 得られた証明を現在の結論に適用する。 偶数には非正整数を選びます。 Lean：`exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩`\n4. 得られた証明を現在の結論に適用する。 奇数には正整数を選びます。 Lean：`exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩`"

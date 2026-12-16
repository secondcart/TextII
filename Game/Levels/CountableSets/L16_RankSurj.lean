import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 16
Title "整数の番号付けは全射"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。
"

/-- 整数の番号付けは全射。 -/
Statement : Function.Surjective TextII.intRank := by
  Hint (strict := true) "任意の自然数の番号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro k`"
  intro k
  Hint (strict := true) "偶数と奇数に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hk : {k} % 2 = 0`"
  by_cases hk : k % 2 = 0
  Hint (strict := true) "偶数には非正整数を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨-(({k} / 2 : ℕ) : ℤ), TextII.intRankEven {k} {hk}⟩`"
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  Hint (strict := true) "目標は `∃ a, TextII.intRank a = {k}` です。奇数には正整数を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨(({k} / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd {k} {hk}⟩`"
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

NewTheorem TextII.intRankOdd

Conclusion "
### 証明を振り返る
自然数の番号は偶数か奇数のどちらかです。それぞれの枝で原像を構成できたので、どの番号にも対応する整数が存在します。
"

import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 16
Title "整数の番号付けは全射"

Introduction "
第14・15問の計算を、番号から入力を探す一つの手順にまとめます。与えられた k の何を調べれば、使う等式を決められますか。
"

/-- 整数の番号付けは全射。 -/
Statement : Function.Surjective TextII.intRank := by
  Hint "任意の自然数の番号を取ります。"
  Hint (hidden := true) "入力例　`intro k`"
  intro k
  Hint (strict := true) "偶数と奇数に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hk : {k} % 2 = 0`"
  by_cases hk : k % 2 = 0
  Hint "この余りの場合は、第14問の等式を使ってどの原像を渡せますか。"
  Hint (hidden := true) "入力例　`exact ⟨-(({k} / 2 : ℕ) : ℤ), TextII.intRankEven {k} {hk}⟩`"
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  Hint "残りの場合は、第15問でどの入力を調べましたか。"
  Hint (hidden := true) "入力例　`exact ⟨(({k} / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd {k} {hk}⟩`"
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

NewTheorem TextII.intRankOdd

Conclusion "
### 証明を振り返る
2 で割った余りが 0 なら第14問、それ以外なら第15問で原像を与えられます。どの自然数にも対応する整数があるので全射です。
"

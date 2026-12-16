import Game.Topics.Quantifiers

World "Quantifiers"
Level 9
Title "すべての実数より大きい実数は存在しない"

Introduction "
前問と量化順序が逆です。一つの y がすべての x より大きいと仮定し、矛盾を導きます。

途中で `y > y + 1` が分かると、どの条件に使えるでしょうか。
"

/-- すべての実数より大きい実数は存在しない。 -/
Statement : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  Hint (strict := true) "すべての実数より大きい実数が一つ存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "その候補と、どんな実数を渡しても候補の方が大きいという性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨y, hy⟩`"
  rcases h with ⟨y, hy⟩
  Hint (strict := true) "「どんな実数」にも、候補に 1 を加えた実数が含まれます。これを代入しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : {y} > {y} + 1 := {hy} ({y} + 1)`"
  have hbad : y > y + 1 := hy (y + 1)
  Hint (strict := true) "候補が自分に 1 を足した数より大きいことになりました。差を取れば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
候補 y がどんな数でも、x = y+1 とすれば y > x は破れます。すべての x に共通する y を先に選ぶという要求は、x ごとに y を選べる場合より強いのです。
"

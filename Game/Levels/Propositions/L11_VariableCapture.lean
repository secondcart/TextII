import Game.Topics.Propositions

World "Propositions"
Level 11
Title "変数捕獲：名前を変えると意味が変わる例"

Introduction "
前に扱った `∃ x : ℝ, x > y` では、y は自由に残っています。ここで x を不用意に y に変更すると `∃ y : ℝ, y > y` になります。
後者では左右の y がともに存在量化に束縛され、同じ実数を指します。この誤った名前変更を変数捕獲と呼びます。元の式とは別の主張です。後者が偽であることを証明しましょう。
"

/-- 変数捕獲：名前を変えると意味が変わる例。 -/
Statement : ¬ (∃ y : ℝ, y > y) := by
  Hint (strict := true) "自分自身より大きい実数が存在すると仮定してみましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "存在の仮定から実数を一つ取り出すと、その数と自身の大小関係も得られます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨y, hy⟩`"
  rcases h with ⟨y, hy⟩
  Hint (strict := true) "同じ実数を両辺から引くと、0 が 0 より大きいという矛盾が現れます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

Conclusion "
### 証明を振り返る
y より大きい x があるという文で x をうっかり y に変えると、元からあった y まで量化されてしまいます。どんな実数も自分自身より大きくないので、変更後の文は偽です。
"

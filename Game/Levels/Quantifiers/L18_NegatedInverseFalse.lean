import Game.Topics.Quantifiers

World "Quantifiers"
Level 18
Title "否定文を作ることと真偽の判定"

Introduction "
前問の否定は ∃ x, ∀ y, x+y≠0 です。正しく否定した文であっても真とは限りません。その否定文が偽であることを示します。
"

/-- 否定文を作ることと真偽の判定。 -/
Statement : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  Hint (strict := true) "何を足しても 0 にならない実数があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "その実数と、すべての相手について和が 0 でないという性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx⟩`"
  rcases h with ⟨x, hx⟩
  Hint (strict := true) "相手としてその実数の符号を反転した数を使います。和が 0 だと示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hx} (-{x})`"
  apply hx (-x)
  Hint (strict := true) "実数とその加法逆元の和を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
何を足しても 0 にならない x があると仮定すると、相手として −x を選ぶこともできます。すると和が 0 になって矛盾するので、そのような x はありません。
"

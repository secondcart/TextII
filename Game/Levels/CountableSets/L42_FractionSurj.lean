import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 42
Title "符号付き分数写像は全射"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。
"

/-- 符号付き分数写像は全射。 -/
Statement : Function.Surjective TextII.fraction := by
  Hint (strict := true) "任意の有理数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro r`"
  intro r
  Hint (strict := true) "分子と正の分母を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨({r}.num, ⟨{r}.den, {r}.den_pos⟩), ?_⟩`"
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  Hint (strict := true) "分数表示を復元します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Rat.num_div_den {r}`"
  exact Rat.num_div_den r

NewDefinition TextII.fraction
NewTheorem TextII.positiveRationalsCountable

Conclusion "
### 証明を振り返る
分子に負の整数と 0 も許せば、分母を正に保ったまま任意の有理数を表せます。各有理数の分子と分母が原像です。
"

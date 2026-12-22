import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 42
Title "符号付き分数写像は全射"

Introduction "
0 や負の数にも届くように分数の写像を広げます。第40問で必要だった分子の型変換を、どのように省けますか。
"

/-- 符号付き分数写像は全射。 -/
Statement : Function.Surjective TextII.fraction := by
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例　`intro r`"
  intro r
  Hint "既約分数から、整数と正の自然数の組をどう取り出せますか。"
  Hint (hidden := true) "入力例　`refine ⟨({r}.num, ⟨{r}.den, {r}.den_pos⟩), ?_⟩`"
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  Hint "分数表示を復元します。"
  Hint (hidden := true) "入力例　`exact Rat.num_div_den {r}`"
  exact Rat.num_div_den r

NewDefinition TextII.fraction
NewTheorem TextII.positiveRationalsCountable

Conclusion "
### 証明を振り返る
分子を整数にしておけば、任意の有理数 r に対し `r.num` がそのまま使えます。`r.den_pos` で分母に正性を添えると、`Rat.num_div_den r` が原像の条件を示します。
"

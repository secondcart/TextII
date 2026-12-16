import Game.Topics.Inference
open scoped Classical

World "Inference"
Level 1
Title "排中律：どちらか一方は成り立つ"

Introduction "
恒真式は、命題変数にどのような真理値を割り当てても真になる論理式です。古典論理では P と ¬ P の少なくとも一方が成り立ちます。古典論理を使う準備として、この問題ではあらかじめ `open scoped Classical` を指定しています。二つの場合を順に処理しましょう。
"

/-- 排中律：どちらか一方は成り立つ。 -/
Statement (P : Prop) : P ∨ ¬ P := by
  Hint (strict := true) "どんな命題 P に対しても、真の場合と偽の場合のどちらかを考えるのが排中律です。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "真の枝では左の P を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "場合分けで得た肯定の証明を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "偽の枝では右の「P でない」を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "ここで得た仮定は P の否定です。結論の右側に一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTactic «classical»
NewTheorem Classical.em

Conclusion "
### 証明を振り返る
P が真なら左の P、偽なら右の ¬P が成り立ちます。これは排中律による場合分けであり、任意の P の真偽を機械的に判定する手順を得たわけではありません。
"

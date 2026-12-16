import Game.Topics.Connectives

World "Connectives"
Level 6
Title "命題の真偽による場合分け"

Introduction "
`by_cases hp : P` は P が成り立つ場合と成り立たない場合に分けます。任意の命題 P についてこの場合分けを行うときは、古典論理の排中律を利用できます。今回のゴールそのものが排中律です。
"

/-- 命題の真偽による場合分け。 -/
Statement (P : Prop) : P ∨ ¬ P := by
  Hint (strict := true) "P が成り立つ場合と成り立たない場合に分けると、どちらにも結論の候補があります。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "P が成り立つ場合なので、選言の左側を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "この場合に得た P の証明をそのまま使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "P が成り立たない場合は、右側の否定を選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "場合分けで得た仮定自体が、P の否定になっています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTactic by_cases

Conclusion "
### 紙の証明
P が真なら選言の左が、P が偽なら右が成り立ちます。ここで二つの場合を尽くせるという根拠は古典論理の排中律です。この操作は、与えられた P が実際にどちらかを計算するものではありません。
"

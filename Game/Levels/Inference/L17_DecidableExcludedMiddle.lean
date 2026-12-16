import Game.Topics.Inference

World "Inference"
Level 17
Title "決定可能性が与えられた命題の排中律"

Introduction "
`[Decidable P]` は P の決定可能性が型クラスの仮定として与えられていることを意味します。今回は `classical` を使わず、この仮定で場合分けします。決定可能性があることが常に実行可能な計算方法を意味するわけではありません。
"

/-- 決定可能性が与えられた命題の排中律。 -/
Statement (P : Prop) [Decidable P] : P ∨ ¬ P := by
  Hint (strict := true) "P を判定できるという情報が与えられています。判定の二つの結果に分かれましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "真と判定された枝です。選言の左側を示します。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "真の枝で得た証明が P そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "偽と判定された枝では、選言の右側を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "この判定結果には P が成立しないという証明が含まれています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 紙の証明
命題 P を判定できるという仮定から、P の証明か P の否定の証明のいずれかを取り出せる。前者なら選言の左を、後者なら右を選んで結論を得る。
"

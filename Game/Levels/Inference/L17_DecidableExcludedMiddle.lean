import Game.Topics.Inference

World "Inference"
Level 17
Title "決定可能性が与えられた命題の排中律"

Introduction "
`[Decidable P]` は P の決定可能性が型クラスの仮定として与えられていることを意味します。今回は `classical` を使わず、この仮定で場合分けします。決定可能性があることが常に実行可能な計算方法を意味するわけではありません。
"

/-- 決定可能性が与えられた命題の排中律。表示された命題を証明してください。 -/
Statement (P : Prop) [Decidable P] : P ∨ ¬ P := by
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で二つの場合を作ります。"
  by_cases hp : P
  Hint "選言の左側を示す。"
  Hint (hidden := true) "P の場合は `left`。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}`。"
  exact hp
  Hint "選言の右側を示す。"
  Hint (hidden := true) "¬P の場合は `right`。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}`。"
  exact hp

Conclusion "
第1問は任意の P に対して古典論理を用いました。この問題では決定可能性が仮定されています。与えられた Decidable P が非計算的な場合もあるため、決定可能性という型と実際に計算できる手続きを区別します。
"

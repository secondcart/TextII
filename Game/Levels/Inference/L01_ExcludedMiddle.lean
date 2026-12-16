import Game.Topics.Inference

World "Inference"
Level 1
Title "排中律：どちらか一方は成り立つ"

Introduction "
恒真式は、命題変数にどのような真理値を割り当てても真になる論理式です。古典論理では P と ¬ P の少なくとも一方が成り立ちます。今回は `classical` を明示し、二つの場合を順に処理します。
"

/-- 排中律：どちらか一方は成り立つ。表示された命題を証明してください。 -/
Statement (P : Prop) : P ∨ ¬ P := by
  Hint "古典論理を利用することを明示します。。"
  Hint (hidden := true) "古典論理を利用することを明示します。`classical`。"
  classical
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で P が成り立つ場合と成り立たない場合に分けます。"
  by_cases hp : P
  Hint "第1の場合には P が成り立っています。 で左側を選びます。"
  Hint (hidden := true) "第1の場合には P が成り立っています。`left` で左側を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を証明します。"
  exact hp
  Hint "第2の場合には ¬ P が成り立っています。 で右側を選びます。"
  Hint (hidden := true) "第2の場合には ¬ P が成り立っています。`right` で右側を選びます。"
  right
  Hint "。同じ名前でもこの場合には ¬ P の証明です。"
  Hint (hidden := true) "`exact {hp}`。同じ名前でもこの場合には ¬ P の証明です。"
  exact hp

NewTactic «classical»
NewTheorem Classical.em

Conclusion "
この証明は一般の排中律を前提とする古典的な場合分けです。排中律を古典論理なしで証明したわけではありません。既存定理 `Classical.em P` でも示せます。
"

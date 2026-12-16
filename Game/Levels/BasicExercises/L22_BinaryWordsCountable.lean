import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 22
Title "有限0–1列全体は可算"

Introduction "
Sigma は長さによって第二成分の型が変化する依存和型です。数学的には可算個の有限集合の非交和です。
"

/-- 有限0–1列全体は可算。 -/
Statement : Countable TextII.BinaryWords := by
  Hint (strict := true) "長さの可算性と各長さの有限性から、依存和型の可算性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`infer_instance`"
  infer_instance

NewDefinition TextII.BinaryWords
NewTheorem TextII.fixedLengthFinite

Conclusion "
### 紙の証明
長さを一つ固定した二値列の集合は有限である。列の長さは自然数で指定できるので、長さとその長さの列との組全体は可算個の有限集合を合わせたものとなり、可算である。
"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 16
Title "隣接する自然数から小さい方を選ぶ"

Introduction "
A_n は n と n+1 からなる集合です。明示的に n を選ぶので一般の選択原理は不要です。
"

/-- 隣接する自然数から小さい方を選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  Hint (strict := true) "任意の自然数 n を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "{n} は最初に挿入した元です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_insert_iff.mpr (Or.inl rfl)`"
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

NewDefinition TextII.adjacentFamily
NewTheorem TextII.countableChoice

Conclusion "
### 紙の証明
n 番目の集合は n と n+1 からなる。どの n に対しても n 自身がこの集合に属するので、n をそのまま返す関数は選択関数の条件を満たす。
"

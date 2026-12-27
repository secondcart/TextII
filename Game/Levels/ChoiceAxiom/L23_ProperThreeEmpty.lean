import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 23
Title "三元集合の真部分集合を一つ見つける"

Introduction "
`Fin 3` の真部分集合を包含で並べます。空集合はこの族 `TextII.properThree` の元でしょうか。

ここでいう真部分集合は、`Fin 3` 全体とは異なる部分集合です。
"

/-- 三元集合の真部分集合を一つ見つける。 -/
Statement : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  Hint "空集合が全体に等しいと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全体集合に入る具体的な元を一つ挙げます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0`"
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  Hint "等号を逆向きに使って、その元の所属先を空集合に替えます。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {hx}`"
  rw [← h] at hx
  Hint "何も含まないはずの集合に元が入ってしまいました。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

NewDefinition TextII.properThree
NewTheorem TextII.properThreeEmpty
DisabledTheorem TextII.properThreeEmpty

Conclusion "
### 証明を振り返る
空集合には元がなく、`Fin 3` 全体には元があります。この違いから、真部分集合の族には少なくとも一つ元があると分かります。
"

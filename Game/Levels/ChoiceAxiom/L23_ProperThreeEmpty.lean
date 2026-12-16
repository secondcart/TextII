import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 23
Title "三元集合の真部分集合に空集合が含まれる"

Introduction "
包含で並べた集合族のうち、どの二つを取っても一方が他方を含むものを鎖と呼びます。鎖の中の極大元が鎖全体の上界になる理由を考えます。

途中で `0 ∈ univ` が分かると、どの条件に使えるでしょうか。
"

/-- 三元集合の真部分集合に空集合が含まれる。 -/
Statement : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  Hint (strict := true) "空集合が全体集合と等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全体集合は0を含みます。途中で使う `0 ∈ univ` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0`"
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  Hint (strict := true) "等号で空集合への所属に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {hx}`"
  rw [← h] at hx
  Hint (strict := true) "空集合への所属は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

NewDefinition TextII.properThree
NewTheorem TextII.unitIntervalNotWellOrdered

Conclusion "
### 証明を振り返る
空集合は三元集合の部分集合で、三元集合そのものとは違います。したがって真部分集合の全体には少なくとも一つ元があります。
"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 39
Title "合併は族の各元を含む"

Introduction "
可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 合併は族の各元を含む。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  Hint (strict := true) "{J} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a ha`"
  intro a ha
  Hint (strict := true) "{J} を証人として合併への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, {ha}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

NewTheorem TextII.chainUnionProper

Conclusion "
### 証明を振り返る
族に属する一つの集合の元を取ると、その集合自身が合併への所属の証人です。したがって合併は包含順序で族の各元以上です。
"

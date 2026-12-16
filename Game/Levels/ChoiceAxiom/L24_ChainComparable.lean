import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 24
Title "鎖の二つの元は比較可能"

Introduction "
Mathlib の IsChain は異なる元の比較可能性を表します。反射的な関係 ≤ については total で同じ元の場合も含めた比較可能性が得られます。
"

/-- 鎖の二つの元は比較可能。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  Hint (strict := true) "鎖の比較可能性を二つの元に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hC}.total {hX} {hY}`"
  exact hC.total hX hY

NewDefinition IsChain
NewTheorem TextII.properThreeEmpty IsChain.total

Conclusion "
### 証明を振り返る
鎖の中では、どの二集合も一方が他方に含まれます。二集合が等しい場合も包含が成り立つので、比較から漏れません。
"

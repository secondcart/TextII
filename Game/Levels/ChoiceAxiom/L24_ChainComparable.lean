import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 24
Title "鎖の二つの元は比較可能"

Introduction "Mathlib の IsChain は異なる元の比較可能性を表します。反射的な関係 ≤ については total で同じ元の場合も含めた比較可能性が得られます。"

/-- 鎖の二つの元は比較可能。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  Hint "鎖の比較可能性を二つの元に適用します。"
  Hint (hidden := true) "入力例：`exact hC.total hX hY`。変数名は画面に合わせてください。"
  exact hC.total hX hY

NewDefinition IsChain
NewTheorem TextII.properThreeEmpty IsChain.total

Conclusion "鎖の二つの元は比較可能を証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 鎖の比較可能性を二つの元に適用します。 Lean：`exact hC.total hX hY`"

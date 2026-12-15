import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 25
Title "鎖の極大元は鎖の上界になる"

Introduction "Maximal は集合への所属と極大性を表します。鎖では比較可能性があるため、鎖の極大元は最大元でもあります。"

/-- 鎖の極大元は鎖の上界になる。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  Hint "鎖の任意の元 X を取ります。"
  intro X hX
  Hint "鎖の比較可能性を使います。"
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  Hint "X が M 以下なら結論です。"
  exact hXM
  Hint "M が X 以下でも、極大性から X は M 以下です。"
  exact hM.2 hX hMX

NewDefinition Maximal
NewTheorem TextII.choiceChainComparable

Conclusion "鎖の極大元は鎖の上界になるを証明できました。"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 25
Title "鎖の極大元は鎖の上界になる"

Introduction "
Maximal は集合への所属と極大性を表します。鎖では比較可能性があるため、鎖の極大元は最大元でもあります。
"

/-- 鎖の極大元は鎖の上界になる。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  Hint (strict := true) "鎖の任意の元 X を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro X hX`"
  intro X hX
  Hint (strict := true) "鎖の比較可能性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.choiceChainComparable {C} {hC} {X} {M} {hX} {hM}.1 with hXM | hMX`"
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  Hint (strict := true) "{X} が {M} 以下なら結論です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hXM}`"
  exact hXM
  Hint (strict := true) "{M} が {X} 以下でも、極大性から {X} は {M} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hM}.2 {hX} {hMX}`"
  exact hM.2 hX hMX

NewDefinition Maximal
NewTheorem TextII.choiceChainComparable

Conclusion "
### 証明を振り返る
極大元と鎖の各元は比較できます。極大元を含む側の元でも極大性により一致するので、鎖のすべての元が極大元に含まれます。
"

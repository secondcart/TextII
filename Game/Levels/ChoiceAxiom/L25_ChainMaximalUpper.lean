import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 25
Title "鎖の極大元は鎖の上界になる"

Introduction "Maximal は集合への所属と極大性を表します。鎖では比較可能性があるため、鎖の極大元は最大元でもあります。"

/-- 鎖の極大元は鎖の上界になる。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  Hint "鎖の任意の元 X を取ります。"
  Hint (hidden := true) "入力例：`intro X hX`。変数名は画面に合わせてください。"
  intro X hX
  Hint "鎖の比較可能性を使います。"
  Hint (hidden := true) "入力例：`rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX`。変数名は画面に合わせてください。"
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  Hint "X が M 以下なら結論です。"
  Hint (hidden := true) "入力例：`exact hXM`。変数名は画面に合わせてください。"
  exact hXM
  Hint "M が X 以下でも、極大性から X は M 以下です。"
  Hint (hidden := true) "入力例：`exact hM.2 hX hMX`。変数名は画面に合わせてください。"
  exact hM.2 hX hMX

NewDefinition Maximal
NewTheorem TextII.choiceChainComparable

Conclusion "鎖の極大元は鎖の上界になるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 鎖の任意の元 X を取ります。 Lean：`intro X hX`\n2. 仮定を分解し、必要な証人や条件を取り出す。 鎖の比較可能性を使います。 Lean：`rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX`\n3. 得られた証明を現在の結論に適用する。 X が M 以下なら結論です。 Lean：`exact hXM`\n4. 得られた証明を現在の結論に適用する。 M が X 以下でも、極大性から X は M 以下です。 Lean：`exact hM.2 hX hMX`"

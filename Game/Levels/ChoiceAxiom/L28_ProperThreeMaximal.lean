import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 28
Title "Zornの補題：三元集合の真部分集合の極大元"

Introduction "
Zorn の補題が保証するのは極大元です。最大元とは異なります。この半順序集合は二元部分集合を三つ極大元として持ち、最大元はありません。
"

/-- Zornの補題：三元集合の真部分集合の極大元。 -/
Statement : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  Hint (strict := true) "真部分集合全体に Zorn の補題を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply zorn_le₀ TextII.properThree`"
  apply zorn_le₀ TextII.properThree
  Hint (strict := true) "任意の鎖の上界の存在は前問で証明しました。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.properChainBound`"
  exact TextII.properChainBound

NewTheorem TextII.properChainBound zorn_le₀

Conclusion "
### 証明を振り返る
真部分集合からなる各鎖に上界を用意できたので、Zorn の補題を使えます。得られるのは真部分集合の中でこれ以上広げられない集合です。
"

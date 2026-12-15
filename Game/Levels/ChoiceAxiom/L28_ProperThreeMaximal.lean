import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 28
Title "Zornの補題：三元集合の真部分集合の極大元"

Introduction "Zorn の補題が保証するのは極大元です。最大元とは異なります。この半順序集合は二元部分集合を三つ極大元として持ち、最大元はありません。"

/-- Zornの補題：三元集合の真部分集合の極大元。 -/
Statement : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  Hint "真部分集合全体に Zorn の補題を適用します。"
  apply zorn_le₀ TextII.properThree
  Hint "任意の鎖の上界の存在は前問で証明しました。"
  exact TextII.properChainBound

NewTheorem TextII.properChainBound zorn_le₀

Conclusion "Zornの補題：三元集合の真部分集合の極大元を証明できました。"

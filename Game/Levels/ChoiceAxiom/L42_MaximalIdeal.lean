import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 42
Title "命題24.4：Zornの補題による極大イデアルの存在"

Introduction "真のイデアル全体の半順序集合に対し、空の鎖と非空の鎖の上界を準備しました。Zorn の補題がその極大元を保証します。"

/-- 命題24.4：Zornの補題による極大イデアルの存在。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  Hint "真のイデアルの条件を真のイデアル全体への所属に書き換えます。"
  change ∃ M : Set R, Maximal (fun X => X ∈ (TextII.properIdeals : Set (Set R))) M
  Hint "真のイデアル全体に Zorn の補題を適用します。"
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  Hint "全ての鎖について上界の存在を証明済みです。"
  exact TextII.idealChainBound

NewTheorem TextII.idealChainBound TextII.maximalProperIdeal

Conclusion "命題24.4の証明が完成しました。環論の詳細は第VII巻で扱います。ここでは半順序集合、鎖の上界、Zorn の補題という存在証明の構造を理解してください。"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 42
Title "Zornの補題による極大イデアルの存在"

Introduction "
真のイデアル全体の半順序集合に対し、空の鎖と非空の鎖の上界を準備しました。Zorn の補題がその極大元を保証します。
"

/-- Zornの補題による極大イデアルの存在。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  Hint (strict := true) "真のイデアル全体に Zorn の補題を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply zorn_le₀ (TextII.properIdeals : Set (Set {R}))`"
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  Hint (strict := true) "全ての鎖について上界の存在を証明済みです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealChainBound`"
  exact TextII.idealChainBound

NewTheorem TextII.idealChainBound TextII.maximalProperIdeal

Conclusion "
### 紙の証明
真のイデアルを包含で順序付ける。空の鎖には零イデアルを、空でない鎖にはその和集合を上界にできる。和を取る二元は鎖の比較可能性で同じイデアルに収まる。上界も真のイデアルだから Zorn の補題により極大元が存在する。
"

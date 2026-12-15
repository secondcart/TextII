import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 27
Title "演習24.3(3)：全ての鎖が上界を持つ"

Introduction "演習24.3(3)：全ての鎖が上界を持つ。仮定と証明目標を確認しましょう。"

/-- 演習24.3(3)：全ての鎖が上界を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  Hint "C の非空性について場合分けする準備をします。"
  classical
  Hint "非空の場合と空の場合を分けます。"
  by_cases hne : C.Nonempty
  Hint "非空の場合は極大元を取ります。"
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  Hint "M は鎖の元なので真部分集合全体にも属します。"
  refine ⟨M, hSub hM.1, ?_⟩
  Hint "鎖の極大元は鎖の上界になります。"
  exact TextII.chainMaximalUpper C hChain M hM
  Hint "空の場合は空集合を上界に選びます。"
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  Hint "任意の鎖の元を取ったと仮定します。"
  intro X hX
  Hint "鎖が非空でないという仮定に矛盾します。"
  exact False.elim (hne ⟨X, hX⟩)

NewTheorem TextII.finiteChainMaximal

Conclusion "演習24.3(3)：全ての鎖が上界を持つを証明できました。"

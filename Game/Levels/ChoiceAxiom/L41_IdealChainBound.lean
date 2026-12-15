import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 41
Title "任意の真のイデアルの鎖は上界を持つ"

Introduction "任意の真のイデアルの鎖は上界を持つ。仮定と証明目標を確認しましょう。"

/-- 任意の真のイデアルの鎖は上界を持つ。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  Hint "非空性について場合分けします。"
  classical
  Hint "鎖が非空かどうかを調べます。"
  by_cases hne : C.Nonempty
  Hint "非空の場合は合併を上界の候補とします。"
  refine ⟨⋃₀ C, ?_, ?_⟩
  Hint "合併は真のイデアルです。"
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  Hint "鎖の任意の元を取ります。"
  intro J hJ
  Hint "合併は各元を含みます。"
  exact TextII.idealUnionBound C J hJ
  Hint "空の場合は零イデアルを上界に選びます。"
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  Hint "鎖の元を取ったと仮定します。"
  intro J hJ
  Hint "空の鎖に元があることは矛盾です。"
  exact False.elim (hne ⟨J, hJ⟩)

NewDefinition TextII.properIdeals
NewTheorem TextII.nonChainUnionNotIdeal

Conclusion "任意の真のイデアルの鎖は上界を持つを証明できました。"

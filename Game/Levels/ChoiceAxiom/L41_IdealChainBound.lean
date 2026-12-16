import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 41
Title "任意の真のイデアルの鎖は上界を持つ"

Introduction "任意の真のイデアルの鎖は上界を持つ。仮定と証明目標を確認しましょう。"

/-- 任意の真のイデアルの鎖は上界を持つ。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  Hint "非空性について場合分けします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint (strict := true) "鎖が非空かどうかを調べます。"
  Hint (hidden := true) "入力例：`by_cases hne : C.Nonempty`。変数名は画面に合わせてください。"
  by_cases hne : C.Nonempty
  Hint "非空の場合は合併を上界の候補とします。"
  Hint (hidden := true) "入力例：`refine ⟨⋃₀ C, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨⋃₀ C, ?_, ?_⟩
  Hint "合併は真のイデアルです。"
  Hint (hidden := true) "入力例：`exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne`。変数名は画面に合わせてください。"
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  Hint "鎖の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro J hJ`。変数名は画面に合わせてください。"
  intro J hJ
  Hint "合併は各元を含みます。"
  Hint (hidden := true) "入力例：`exact TextII.idealUnionBound C J hJ`。変数名は画面に合わせてください。"
  exact TextII.idealUnionBound C J hJ
  Hint "空の場合は零イデアルを上界に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(\\{0} : Set R), TextII.zeroProperIdeal, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  Hint "鎖の元を取ったと仮定します。"
  Hint (hidden := true) "入力例：`intro J hJ`。変数名は画面に合わせてください。"
  intro J hJ
  Hint "空の鎖に元があることは矛盾です。"
  Hint (hidden := true) "入力例：`exact False.elim (hne ⟨J, hJ⟩)`。変数名は画面に合わせてください。"
  exact False.elim (hne ⟨J, hJ⟩)

NewDefinition TextII.properIdeals
NewTheorem TextII.nonChainUnionNotIdeal

Conclusion "任意の真のイデアルの鎖は上界を持つを証明できました。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 非空性について場合分けします。 Lean：`classical`\n2. 命題の真偽で場合分けする。 鎖が非空かどうかを調べます。 Lean：`by_cases hne : C.Nonempty`\n3. 現在のゴールに対応する証明操作を行う。 非空の場合は合併を上界の候補とします。 Lean：`refine ⟨⋃₀ C, ?_, ?_⟩`\n4. 得られた証明を現在の結論に適用する。 合併は真のイデアルです。 Lean：`exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne`\n5. 仮定を置くか、任意の対象を固定する。 鎖の任意の元を取ります。 Lean：`intro J hJ`\n6. 得られた証明を現在の結論に適用する。 合併は各元を含みます。 Lean：`exact TextII.idealUnionBound C J hJ`\n7. 現在のゴールに対応する証明操作を行う。 空の場合は零イデアルを上界に選びます。 Lean：`refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩`\n8. 仮定を置くか、任意の対象を固定する。 鎖の元を取ったと仮定します。 Lean：`intro J hJ`\n9. 得られた証明を現在の結論に適用する。 空の鎖に元があることは矛盾です。 Lean：`exact False.elim (hne ⟨J, hJ⟩)`"

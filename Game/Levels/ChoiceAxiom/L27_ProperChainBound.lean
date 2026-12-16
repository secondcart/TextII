import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 27
Title "演習24.3(3)：全ての鎖が上界を持つ"

Introduction "演習24.3(3)：全ての鎖が上界を持つ。仮定と証明目標を確認しましょう。"

/-- 演習24.3(3)：全ての鎖が上界を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  Hint "C の非空性について場合分けする準備をします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint (strict := true) "非空の場合と空の場合を分けます。"
  Hint (hidden := true) "入力例：`by_cases hne : C.Nonempty`。変数名は画面に合わせてください。"
  by_cases hne : C.Nonempty
  Hint "非空の場合は極大元を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩`。変数名は画面に合わせてください。"
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  Hint "M は鎖の元なので真部分集合全体にも属します。"
  Hint (hidden := true) "入力例：`refine ⟨M, hSub hM.1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨M, hSub hM.1, ?_⟩
  Hint "鎖の極大元は鎖の上界になります。"
  Hint (hidden := true) "入力例：`exact TextII.chainMaximalUpper C hChain M hM`。変数名は画面に合わせてください。"
  exact TextII.chainMaximalUpper C hChain M hM
  Hint "空の場合は空集合を上界に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨∅, TextII.properThreeEmpty, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  Hint "任意の鎖の元を取ったと仮定します。"
  Hint (hidden := true) "入力例：`intro X hX`。変数名は画面に合わせてください。"
  intro X hX
  Hint "鎖が非空でないという仮定に矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hne ⟨X, hX⟩)`。変数名は画面に合わせてください。"
  exact False.elim (hne ⟨X, hX⟩)

NewTheorem TextII.finiteChainMaximal

Conclusion "演習24.3(3)：全ての鎖が上界を持つを証明できました。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 C の非空性について場合分けする準備をします。 Lean：`classical`\n2. 命題の真偽で場合分けする。 非空の場合と空の場合を分けます。 Lean：`by_cases hne : C.Nonempty`\n3. 仮定を分解し、必要な証人や条件を取り出す。 非空の場合は極大元を取ります。 Lean：`rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩`\n4. 現在のゴールに対応する証明操作を行う。 M は鎖の元なので真部分集合全体にも属します。 Lean：`refine ⟨M, hSub hM.1, ?_⟩`\n5. 得られた証明を現在の結論に適用する。 鎖の極大元は鎖の上界になります。 Lean：`exact TextII.chainMaximalUpper C hChain M hM`\n6. 現在のゴールに対応する証明操作を行う。 空の場合は空集合を上界に選びます。 Lean：`refine ⟨∅, TextII.properThreeEmpty, ?_⟩`\n7. 仮定を置くか、任意の対象を固定する。 任意の鎖の元を取ったと仮定します。 Lean：`intro X hX`\n8. 得られた証明を現在の結論に適用する。 鎖が非空でないという仮定に矛盾します。 Lean：`exact False.elim (hne ⟨X, hX⟩)`"

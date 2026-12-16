import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 33
Title "発展：零イデアルは真のイデアル"

Introduction "ここからは環論の先取りです。CommRing は単位元を持つ可換環、Nontrivial は0と1が異なる非自明性を保証します。ProperIdeal は教科書の四つの条件を直接表した学習用の定義です。"

/-- 発展：零イデアルは真のイデアル。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  Hint "真のイデアルの四つの条件を証明します。"
  Hint (hidden := true) "入力例：`refine ⟨?_, ?_, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "0 は零イデアルに属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr rfl`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "加法の閉性を示します。"
  Hint (hidden := true) "入力例：`intro a b ha hb`。変数名は画面に合わせてください。"
  intro a b ha hb
  Hint (strict := true) "a が0であることを取り出します。"
  Hint (hidden := true) "入力例：`have ha0 : a = 0 := Set.mem_singleton_iff.mp ha`。変数名は画面に合わせてください。"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint (strict := true) "b も0です。"
  Hint (hidden := true) "入力例：`have hb0 : b = 0 := Set.mem_singleton_iff.mp hb`。変数名は画面に合わせてください。"
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  Hint "和が0と等しいことに帰着します。"
  Hint (hidden := true) "入力例：`apply Set.mem_singleton_iff.mpr`。変数名は画面に合わせてください。"
  apply Set.mem_singleton_iff.mpr
  Hint "0+0 は0です。"
  Hint (hidden := true) "入力例：`rw [ha0, hb0, add_zero]`。変数名は画面に合わせてください。"
  rw [ha0, hb0, add_zero]
  Hint "環の元による乗法の閉性を示します。"
  Hint (hidden := true) "入力例：`intro r a ha`。変数名は画面に合わせてください。"
  intro r a ha
  Hint (strict := true) "a が0であることを使います。"
  Hint (hidden := true) "入力例：`have ha0 : a = 0 := Set.mem_singleton_iff.mp ha`。変数名は画面に合わせてください。"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint "積が0と等しいことに帰着します。"
  Hint (hidden := true) "入力例：`apply Set.mem_singleton_iff.mpr`。変数名は画面に合わせてください。"
  apply Set.mem_singleton_iff.mpr
  Hint "r に0を掛けると0です。"
  Hint (hidden := true) "入力例：`rw [ha0, mul_zero]`。変数名は画面に合わせてください。"
  rw [ha0, mul_zero]
  Hint "1 が零イデアルに属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h1`。変数名は画面に合わせてください。"
  intro h1
  Hint "非自明環では1と0は異なります。"
  Hint (hidden := true) "入力例：`exact one_ne_zero (Set.mem_singleton_iff.mp h1)`。変数名は画面に合わせてください。"
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

NewDefinition TextII.ProperIdeal
NewTheorem TextII.choiceFromLeast

Conclusion "発展：零イデアルは真のイデアルを証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 真のイデアルの四つの条件を証明します。 Lean：`refine ⟨?_, ?_, ?_, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 0 は零イデアルに属します。 Lean：`exact Set.mem_singleton_iff.mpr rfl`\n3. 仮定を置くか、任意の対象を固定する。 加法の閉性を示します。 Lean：`intro a b ha hb`\n4. 後で利用する中間結果を証明する。 a が0であることを取り出します。 Lean：`have ha0 : a = 0 := Set.mem_singleton_iff.mp ha`\n5. 後で利用する中間結果を証明する。 b も0です。 Lean：`have hb0 : b = 0 := Set.mem_singleton_iff.mp hb`\n6. 結論を導く定理の前提を新たな目標とする。 和が0と等しいことに帰着します。 Lean：`apply Set.mem_singleton_iff.mpr`\n7. 等式または同値を用いて書き換える。 0+0 は0です。 Lean：`rw [ha0, hb0, add_zero]`\n8. 仮定を置くか、任意の対象を固定する。 環の元による乗法の閉性を示します。 Lean：`intro r a ha`\n9. 後で利用する中間結果を証明する。 a が0であることを使います。 Lean：`have ha0 : a = 0 := Set.mem_singleton_iff.mp ha`\n10. 結論を導く定理の前提を新たな目標とする。 積が0と等しいことに帰着します。 Lean：`apply Set.mem_singleton_iff.mpr`\n11. 等式または同値を用いて書き換える。 r に0を掛けると0です。 Lean：`rw [ha0, mul_zero]`\n12. 仮定を置くか、任意の対象を固定する。 1 が零イデアルに属すると仮定します。 Lean：`intro h1`\n13. 得られた証明を現在の結論に適用する。 非自明環では1と0は異なります。 Lean：`exact one_ne_zero (Set.mem_singleton_iff.mp h1)`"

import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 33
Title "発展：零イデアルは真のイデアル"

Introduction "ここからは環論の先取りです。CommRing は単位元を持つ可換環、Nontrivial は0と1が異なる非自明性を保証します。ProperIdeal は教科書の四つの条件を直接表した学習用の定義です。"

/-- 発展：零イデアルは真のイデアル。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  Hint "真のイデアルの四つの条件を証明します。"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "0 は零イデアルに属します。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "加法の閉性を示します。"
  intro a b ha hb
  Hint "a が0であることを取り出します。"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint "b も0です。"
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  Hint "和が0と等しいことに帰着します。"
  apply Set.mem_singleton_iff.mpr
  Hint "0+0 は0です。"
  rw [ha0, hb0, add_zero]
  Hint "環の元による乗法の閉性を示します。"
  intro r a ha
  Hint "a が0であることを使います。"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint "積が0と等しいことに帰着します。"
  apply Set.mem_singleton_iff.mpr
  Hint "r に0を掛けると0です。"
  rw [ha0, mul_zero]
  Hint "1 が零イデアルに属すると仮定します。"
  intro h1
  Hint "非自明環では1と0は異なります。"
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

NewDefinition TextII.ProperIdeal
NewTheorem TextII.choiceFromLeast

Conclusion "発展：零イデアルは真のイデアルを証明できました。"

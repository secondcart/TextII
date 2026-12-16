import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 33
Title "発展：零イデアルは真のイデアル"

Introduction "
ここからは環論の先取りです。CommRing は単位元を持つ可換環、Nontrivial は0と1が異なる非自明性を保証します。ProperIdeal は四つの条件を直接表した学習用の定義です。
"

/-- 発展：零イデアルは真のイデアル。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  Hint (strict := true) "真のイデアルの四つの条件を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint (strict := true) "0 は零イデアルに属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b ha hb`"
  intro a b ha hb
  Hint (strict := true) "{a} が0であることを取り出します。途中で使う `{a} = 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha0 : {a} = 0 := Set.mem_singleton_iff.mp {ha}`"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint (strict := true) "途中で使う `{b} = 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb0 : {b} = 0 := Set.mem_singleton_iff.mp {hb}`"
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  Hint (strict := true) "和が0と等しいことに帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.mem_singleton_iff.mpr`"
  apply Set.mem_singleton_iff.mpr
  Hint (strict := true) "0+0 は0です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{ha0}, {hb0}, add_zero]`"
  rw [ha0, hb0, add_zero]
  Hint (strict := true) "環の元による乗法の閉性を示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro r a ha`"
  intro r a ha
  Hint (strict := true) "{a} が0であることを使います。途中で使う `{a} = 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha0 : {a} = 0 := Set.mem_singleton_iff.mp {ha}`"
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  Hint (strict := true) "積が0と等しいことに帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.mem_singleton_iff.mpr`"
  apply Set.mem_singleton_iff.mpr
  Hint (strict := true) "{r} に0を掛けると0です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{ha0}, mul_zero]`"
  rw [ha0, mul_zero]
  Hint (strict := true) "1 が零イデアルに属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h1`"
  intro h1
  Hint (strict := true) "非自明環では1と0は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`exact one_ne_zero (Set.mem_singleton_iff.mp {h1})`"
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

NewDefinition TextII.ProperIdeal
NewTheorem TextII.choiceFromLeast add_zero MulZeroClass.mul_zero one_ne_zero

Conclusion "
### 証明を振り返る
零イデアルは加法と環の元による乗法で閉じています。自明でない環では 1 ≠ 0 なので 1 を含まず、真のイデアルです。
"

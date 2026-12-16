import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 38
Title "非空の鎖の合併は真のイデアル"

Introduction "
可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

ここで示すのは `TextII.ProperIdeal (⋃₀ C)` です。
"

/-- 非空の鎖の合併は真のイデアル。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  Hint (strict := true) "四つの条件をそれぞれ証明します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint (strict := true) "目標は `0 ∈ ⋃₀ {C}` です。非空性から0を含みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealUnionZero {C} {hP} {hne}`"
  exact TextII.idealUnionZero C hP hne
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b ha hb`"
  intro a b ha hb
  Hint (strict := true) "鎖の比較可能性を使った補題を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealUnionAdd {C} {hP} {hC} {a} {b} {ha} {hb}`"
  exact TextII.idealUnionAdd C hP hC a b ha hb
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro r a ha`"
  intro r a ha
  Hint (strict := true) "合併の乗法の閉性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealUnionMul {C} {hP} {r} {a} {ha}`"
  exact TextII.idealUnionMul C hP r a ha
  Hint (strict := true) "目標は `1 ∉ ⋃₀ {C}` です。合併には1が含まれません。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealUnionNotOne {C} {hP}`"
  exact TextII.idealUnionNotOne C hP

NewTheorem TextII.idealUnionNotOne

Conclusion "
### 証明を振り返る
非空性から 0 の所属、鎖の比較可能性から加法の閉性、各イデアルの性質から乗法の閉性と 1 の非所属が従います。これで合併も真のイデアルです。
"

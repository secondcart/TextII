import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 38
Title "非空の鎖の合併は真のイデアル"

Introduction "非空の鎖の合併は真のイデアル。仮定と証明目標を確認しましょう。"

/-- 非空の鎖の合併は真のイデアル。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  Hint "四つの条件をそれぞれ証明します。"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "非空性から0を含みます。"
  exact TextII.idealUnionZero C hP hne
  Hint "加法の閉性を示します。"
  intro a b ha hb
  Hint "鎖の比較可能性を使った補題を適用します。"
  exact TextII.idealUnionAdd C hP hC a b ha hb
  Hint "乗法の閉性を示します。"
  intro r a ha
  Hint "合併の乗法の閉性を使います。"
  exact TextII.idealUnionMul C hP r a ha
  Hint "合併には1が含まれません。"
  exact TextII.idealUnionNotOne C hP

NewTheorem TextII.idealUnionNotOne

Conclusion "非空の鎖の合併は真のイデアルを証明できました。"

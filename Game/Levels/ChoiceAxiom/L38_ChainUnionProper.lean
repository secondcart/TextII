import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 38
Title "非空の鎖の合併は真のイデアル"

Introduction "
第34〜37問を合わせます。非空性を使う条件と、鎖であることを使う条件を区別できますか。
"

/-- 非空の鎖の合併は真のイデアル。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  Hint "`TextII.ProperIdeal` の四つの条件を、示してきた順に並べましょう。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "第34問へ、どの集合も真のイデアルであることと族の非空性を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.idealUnionZero {C} {hP} {hne}`"
  exact TextII.idealUnionZero C hP hne
  Hint "和を取る二元と、それぞれが合併に入る証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b ha hb`"
  intro a b ha hb
  Hint "第35問には、同じイデアルで和を取るための鎖の仮定が要ります。"
  Hint (hidden := true) "入力例　`exact TextII.idealUnionAdd {C} {hP} {hC} {a} {b} {ha} {hb}`"
  exact TextII.idealUnionAdd C hP hC a b ha hb
  Hint "掛ける元と掛けられる元のうち、後者についてだけ所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro r a ha`"
  intro r a ha
  Hint "乗法の閉性には第36問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.idealUnionMul {C} {hP} {r} {a} {ha}`"
  exact TextII.idealUnionMul C hP r a ha
  Hint "第37問で、合併も真であるための最後の条件を補います。"
  Hint (hidden := true) "入力例　`exact TextII.idealUnionNotOne {C} {hP}`"
  exact TextII.idealUnionNotOne C hP

NewTheorem TextII.chainUnionProper
DisabledTheorem TextII.chainUnionProper

Conclusion "
### 証明を振り返る
零の所属には非空性を、和の所属には鎖の比較可能性を使いました。環の元による乗法の閉性と単位元の非所属には、各イデアルの条件だけで十分でした。
"

import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 35
Title "二つの実数を比較列の組へ送る単射"

Introduction "
二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

各成分の単射性から直積上の写像の単射性を得ます。
"

/-- 二つの実数を比較列の組へ送る単射。 -/
Statement : Function.Injective TextII.psiPair := by
  Hint (strict := true) "二つの出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "二成分に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint (strict := true) "第一成分について psi の単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.psiInj`"
  apply TextII.psiInj
  Hint (strict := true) "出力の第一成分の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) {h}`"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  Hint (strict := true) "第二成分も psi の単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.psiInj`"
  apply TextII.psiInj
  Hint (strict := true) "出力の第二成分の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) {h}`"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

NewDefinition TextII.psiPair
NewTheorem TextII.interleaveInj

Conclusion "
### 証明を振り返る
平面の二座標を別々に比較列へ移します。どちらの座標もその列から一意に決まるため、列の組から元の点を区別できます。
"

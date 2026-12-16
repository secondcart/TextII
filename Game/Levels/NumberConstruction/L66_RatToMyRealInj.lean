import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 66
Title "有理数から自作実数への単射"

Introduction "有理数から自作実数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数から自作実数への単射。 -/
Statement : Function.Injective TextII.ratToMyReal := by
  Hint "像の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro q r h`。変数名は画面に合わせてください。"
  intro q r h
  Hint "異なる有理数だと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hne`。変数名は画面に合わせてください。"
  by_contra hne
  Hint (strict := true) "商型の等号から代表元の同値性を得ます。"
  Hint (hidden := true) "入力例：`have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h`。変数名は画面に合わせてください。"
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  Hint "異なる定数列が同値でないことに矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.constNotRel q r hne hr`。変数名は画面に合わせてください。"
  exact TextII.constNotRel q r hne hr

NewDefinition TextII.ratToMyReal
NewTheorem TextII.intToMyRatInj TextII.ratToMyRealInj

Conclusion "この問題をクリアしました。次は構造と同型の学習に進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像の等号を仮定します。 Lean：`intro q r h`\n2. 結論の否定を仮定して矛盾を導く。 異なる有理数だと仮定します。 Lean：`by_contra hne`\n3. 後で利用する中間結果を証明する。 商型の等号から代表元の同値性を得ます。 Lean：`have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h`\n4. 得られた証明を現在の結論に適用する。 異なる定数列が同値でないことに矛盾します。 Lean：`exact TextII.constNotRel q r hne hr`"

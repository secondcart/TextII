import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 66
Title "有理数から自作実数への単射"

Introduction "
第43問では異なる列が同じ実数を表しました。有理数を定数列の類として送るとき、同じことが起きないと言えるのはなぜでしょうか。
"

/-- 有理数から自作実数への単射。 -/
Statement : Function.Injective TextII.ratToMyReal := by
  Hint "二つの有理数と、対応する定数列の類の等式を受け取ります。"
  Hint (hidden := true) "入力例　`intro q r h`"
  intro q r h
  Hint "もとの有理数が異なると仮定し、第44問が使える形にします。"
  Hint (hidden := true) "入力例　`by_contra hne`"
  by_contra hne
  Hint (strict := true) "`Quotient.exact` で、二つの定数列が同値だという証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.seqRel (TextII.constSeq {q}) (TextII.constSeq {r}) := Quotient.exact {h}`"
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  Hint "異なる定数列についての第44問と、今取り出した関係を組み合わせます。"
  Hint (hidden := true) "入力例　`exact TextII.constNotRel {q} {r} {hne} {hr}`"
  exact TextII.constNotRel q r hne hr

NewDefinition TextII.ratToMyReal
NewTheorem TextII.intToMyRatInj TextII.ratToMyRealInj
DisabledTheorem TextII.ratToMyRealInj

Conclusion "
### 証明を振り返る
像が一致すれば定数列は同値です。もとの値が異なるなら第44問と矛盾するので、もとの値も一致します。ここで背理法を使った等号は有理数上で判定できます。
"

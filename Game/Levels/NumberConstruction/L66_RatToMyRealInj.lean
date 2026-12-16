import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 66
Title "有理数から自作実数への単射"

Introduction "
数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

途中で `TextII.seqRel (TextII.constSeq q) (TextII.constSeq r)` が分かると、どの条件に使えるでしょうか。
"

/-- 有理数から自作実数への単射。 -/
Statement : Function.Injective TextII.ratToMyReal := by
  Hint (strict := true) "像の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro q r h`"
  intro q r h
  Hint (strict := true) "異なる有理数だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hne`"
  by_contra hne
  Hint (strict := true) "商型の等号から代表元の同値性を得ます。途中で使う `TextII.seqRel (TextII.constSeq {q}) (TextII.constSeq {r})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.seqRel (TextII.constSeq {q}) (TextII.constSeq {r}) := Quotient.exact {h}`"
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  Hint (strict := true) "異なる定数列が同値でないことに矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.constNotRel {q} {r} {hne} {hr}`"
  exact TextII.constNotRel q r hne hr

NewDefinition TextII.ratToMyReal
NewTheorem TextII.intToMyRatInj TextII.ratToMyRealInj

Conclusion "
### 証明を振り返る
異なる有理数を定数列にすると、項ごとの距離は一定の正数です。0 には近づかないので二列は異なる実数を表します。
"

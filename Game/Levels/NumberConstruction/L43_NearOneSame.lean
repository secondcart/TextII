import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 43
Title "異なる Cauchy 列が同じ実数を表す"

Introduction "
第42問の二列はどの番号でも値が違います。それでも第39問で同じ実数を表すことを示せますか。
"

/-- 異なる Cauchy 列が同じ実数を表す。 -/
Statement : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  Hint "第39問の定理に、第42問で示した二列の関係を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.seqMkEq _ _ TextII.nearOneRel`"
  exact TextII.seqMkEq _ _ TextII.nearOneRel

NewTheorem TextII.nearOneRel

Conclusion "
### 証明を振り返る
各項の値は違っても、差が 0 に近づくため、二列は同じ類に入ります。等しいのは `TextII.MyReal` の二つの元です。
"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 43
Title "異なるCauchy列が同じ実数を表す"

Introduction "
数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

同値関係から商型の等号を得ます。
"

/-- 異なるCauchy列が同じ実数を表す。 -/
Statement : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  Hint (strict := true) "同値関係から商型の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.seqMkEq _ _ TextII.nearOneRel`"
  exact TextII.seqMkEq _ _ TextII.nearOneRel

NewTheorem TextII.nearOneRel

Conclusion "
### 証明を振り返る
どの有限の添字でも近似列の値は 1 より大きいままです。それでも差が 0 に近づくため、二列は商型で同じ実数を表します。
"

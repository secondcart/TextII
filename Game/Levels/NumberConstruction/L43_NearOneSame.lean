import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 43
Title "異なるCauchy列が同じ実数を表す"

Introduction "異なるCauchy列が同じ実数を表す。定義と既習の定理を一つずつ使いましょう。"

/-- 異なるCauchy列が同じ実数を表す。 -/
Statement : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  Hint "同値関係から商型の等号を得ます。"
  exact TextII.seqMkEq _ _ TextII.nearOneRel

NewTheorem TextII.nearOneRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

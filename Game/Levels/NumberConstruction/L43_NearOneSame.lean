import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 43
Title "異なるCauchy列が同じ実数を表す"

Introduction "異なるCauchy列が同じ実数を表す。定義と既習の定理を一つずつ使いましょう。"

/-- 異なるCauchy列が同じ実数を表す。 -/
Statement : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  Hint "同値関係から商型の等号を得ます。"
  Hint (hidden := true) "入力例：`exact TextII.seqMkEq _ _ TextII.nearOneRel`。変数名は画面に合わせてください。"
  exact TextII.seqMkEq _ _ TextII.nearOneRel

NewTheorem TextII.nearOneRel

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 同値関係から商型の等号を得ます。 Lean：`exact TextII.seqMkEq _ _ TextII.nearOneRel`"

import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 28
Title "有理数の加法は代表元によらない"

Introduction "有理数の加法は代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の加法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  Hint "中間の代表元を指定します。"
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  Hint "第一の取り替えです。"
  exact TextII.ratAddLeft p p' q hp
  Hint "第二の取り替えです。"
  exact TextII.ratAddRight p' q q' hq

NewTheorem TextII.ratAddRight

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

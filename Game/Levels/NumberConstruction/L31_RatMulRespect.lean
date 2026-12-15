import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 31
Title "有理数の乗法は代表元によらない"

Introduction "有理数の乗法は代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の乗法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  Hint "中間の代表元を指定します。"
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  Hint "第一代表元を変えます。"
  exact TextII.ratMulLeft p p' q hp
  Hint "第二代表元を変えます。"
  exact TextII.ratMulRight p' q q' hq

NewTheorem TextII.ratMulRight

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

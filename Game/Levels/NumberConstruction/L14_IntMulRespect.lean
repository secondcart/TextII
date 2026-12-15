import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 14
Title "演習26.3(2)-B：両方の代表元を取り替える"

Introduction "演習26.3(2)-B：両方の代表元を取り替える。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(2)-B：両方の代表元を取り替える。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  Hint "中間に第一代表元だけを変えた組を置きます。"
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  Hint "第一代表元の取り替えを適用します。"
  exact TextII.intMulLeft p p' q hp
  Hint "第二代表元を第一に移します。"
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  Hint "第一代表元の取り替えを再利用します。"
  exact TextII.intMulLeft q q' p' hq

NewTheorem TextII.intMulPairComm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

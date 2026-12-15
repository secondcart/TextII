import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 25
Title "演習26.3(3)-B：分母零を許すと推移性が壊れる"

Introduction "演習26.3(3)-B：分母零を許すと推移性が壊れる。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(3)-B：分母零を許すと推移性が壊れる。 -/
Statement : ¬ TextII.RelTrans TextII.rawRatRel := by
  Hint "推移性を仮定します。"
  intro h
  Hint "二つの関係から第三の関係が従うはずです。"
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  Hint "しかし交差積は異なります。"
  change (1 : ℤ) * 1 = 1 * 2 at he
  Hint "数値の矛盾です。"
  norm_num at he

NewTheorem TextII.rawRatSecond

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

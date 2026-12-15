import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 29
Title "発展：有理数の乗法と第一代表元"

Introduction "発展：有理数の乗法と第一代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の乗法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  Hint "仮定を展開します。"
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  Hint "代表元の乗法を展開します。"
  change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)
  Hint "仮定の交差積に第二の分子と分母を掛けます。"
  linear_combination (q.1 * q.2.val) * hp

NewDefinition TextII.ratMulPair
NewTheorem TextII.ratAddRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

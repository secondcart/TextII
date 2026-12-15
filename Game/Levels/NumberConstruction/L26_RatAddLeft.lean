import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 26
Title "発展：有理数の加法と第一代表元"

Introduction "発展：有理数の加法と第一代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の加法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  Hint "仮定の交差積を展開します。"
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  Hint "加法の代表元を展開します。"
  change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)
  Hint "差は仮定の等式の差に分母の平方を掛けたものです。"
  linear_combination (q.2.val ^ 2) * hp

NewDefinition TextII.ratAddPair
NewTheorem TextII.rawRatNotTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

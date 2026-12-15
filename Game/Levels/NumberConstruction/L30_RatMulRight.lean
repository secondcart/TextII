import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 30
Title "発展：有理数の乗法と第二代表元"

Introduction "発展：有理数の乗法と第二代表元。定義と既習の定理を一つずつ使いましょう。"

/-- 発展：有理数の乗法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  Hint "仮定を展開します。"
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  Hint "目標を展開します。"
  change (p.1 * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.1)
  Hint "第一の分子と分母を掛けます。"
  linear_combination (p.1 * p.2.val) * hq

NewTheorem TextII.ratMulLeft

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

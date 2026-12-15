import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 16
Title "符号の反転も代表元によらない"

Introduction "符号の反転も代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 符号の反転も代表元によらない。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  Hint "交差和の仮定を展開します。"
  change p.1 + q.2 = p.2 + q.1 at h
  Hint "符号反転後の交差和です。"
  change p.2 + q.1 = p.1 + q.2
  Hint "等号を反転させます。"
  exact h.symm

NewTheorem TextII.intMulMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

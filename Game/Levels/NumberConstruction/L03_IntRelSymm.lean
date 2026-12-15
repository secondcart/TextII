import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 3
Title "整数の関係：対称性"

Introduction "整数の関係：対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数の関係：対称性。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  Hint "仮定を交差和の等式にします。"
  change p.1 + q.2 = p.2 + q.1 at h
  Hint "目標の交差和も明示します。"
  change q.1 + p.2 = q.2 + p.1
  Hint "線形算術で等号を得ます。"
  omega

NewTheorem TextII.intRelRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

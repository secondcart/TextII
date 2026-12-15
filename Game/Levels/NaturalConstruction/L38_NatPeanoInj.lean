import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 38
Title "通常の自然数：後者の等号から元の等号"

Introduction "通常の自然数：後者の等号から元の等号。仮定と証明目標を確認しましょう。"

/-- 通常の自然数：後者の等号から元の等号。 -/
Statement (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  Hint "第17回で証明した Nat.succ の単射性を使います。"
  exact TextII.succInjective h


Conclusion "通常の自然数：後者の等号から元の等号を証明できました。"

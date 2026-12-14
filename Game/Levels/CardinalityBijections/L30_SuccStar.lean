import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 30
Title "自然数の例：A* の元は偶数"

Introduction "各段階が2nの一点集合であるため、その和集合は偶数全体です。"

/-- 自然数の例：A* の元は偶数。 -/
Statement (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "A* への所属を仮定します。"
  intro ha
  Hint "所属する段階を取り出します。"
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  Hint "段階を一点集合に書き換えます。"
  rw [TextII.succStageExample n] at hn
  Hint "偶数である証人 n を選びます。"
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  Hint "偶数であると仮定します。"
  intro h
  Hint "証人 n と等号を取り出します。"
  rcases h with ⟨n, hn⟩
  Hint "所属する段階を示す形にします。"
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  Hint "段階 n を選びます。"
  refine ⟨n, ?_⟩
  Hint "段階の形を書き換えます。"
  rw [TextII.succStageExample n]
  Hint "等号から一点集合への所属を示します。"
  exact Set.mem_singleton_iff.mpr hn

NewTheorem TextII.succStageExample

Conclusion "ここで証明した内容を次の問題でも利用します。"

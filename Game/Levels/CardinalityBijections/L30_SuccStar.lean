import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 30
Title "自然数の例：A* の元は偶数"

Introduction "
f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

各段階が2nの一点集合であるため、その和集合は偶数全体です。
"

/-- 自然数の例：A* の元は偶数。 -/
Statement (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "A* への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro ha`"
  intro ha
  Hint (strict := true) "所属する段階を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.sbStarMem Nat.succ Nat.succ {a}).mp {ha} with ⟨n, hn⟩`"
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  Hint (strict := true) "段階を一点集合に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.succStageExample {n}] at {hn}`"
  rw [TextII.succStageExample n] at hn
  Hint (strict := true) "偶数である証人 {n} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{n}, Set.mem_singleton_iff.mp {hn}⟩`"
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  Hint (strict := true) "偶数であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人 n と等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨n, hn⟩`"
  rcases h with ⟨n, hn⟩
  Hint (strict := true) "所属する段階を示す形にします。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.sbStarMem Nat.succ Nat.succ {a}).mpr`"
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  Hint (strict := true) "段階 {n} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "段階の形を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.succStageExample {n}]`"
  rw [TextII.succStageExample n]
  Hint (strict := true) "等号から一点集合への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr {hn}`"
  exact Set.mem_singleton_iff.mpr hn

NewTheorem TextII.succStageExample

Conclusion "
### 証明を振り返る
A* に属する数は、ある第 n 段階に属するので 2n と書けます。段階の添字 n がそのまま偶数性の証人です。
"

import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 27
Title "1は偶数ではない"

Introduction "1は偶数ではない。定義と既習の定理を一つずつ使いましょう。"

/-- 1は偶数ではない。 -/
Statement : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  Hint "1が偶数と仮定します。"
  intro h
  Hint "2倍して1になる整数を取り出します。"
  rcases h with ⟨n, hn⟩
  Hint "そのような整数は存在しません。"
  omega

NewTheorem TextII.doubleNotMul

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

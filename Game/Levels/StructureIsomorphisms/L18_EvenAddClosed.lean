import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 18
Title "偶数の加法についての閉性"

Introduction "偶数の加法についての閉性。定義と既習の定理を一つずつ使いましょう。"

/-- 偶数の加法についての閉性。 -/
Statement (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  Hint "xが偶数であることを利用します。"
  rcases x.property with ⟨m, hm⟩
  Hint "yが偶数であることも利用します。"
  rcases y.property with ⟨n, hn⟩
  Hint "和を表す証人を選びます。"
  refine ⟨m + n, ?_⟩
  Hint "二つの偶数を2の倍数として書き換えます。"
  rw [hm, hn]
  Hint "分配法則で等号を証明します。"
  ring

NewTheorem TextII.evenSix

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

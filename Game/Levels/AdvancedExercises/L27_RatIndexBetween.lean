import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 27
Title "異なる実数の間に現れる列挙の添字"

Introduction "有理数の稠密性は教科書が使用を認めている定理です。"

/-- 異なる実数の間に現れる列挙の添字。 -/
Statement {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  Hint "有理数の稠密性から二つの実数の間の有理数を取ります。"
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  Hint "列挙の全射性からその有理数の添字を取ります。"
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  Hint "添字を証人にします。"
  refine ⟨n, ?_⟩
  Hint "有理数の等式で書き換えます。"
  rw [hn]
  Hint "二つの不等式をまとめます。"
  exact ⟨hx,hy⟩

NewTheorem TextII.ratEnumSurj exists_rat_btwn

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"

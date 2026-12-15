import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 51
Title "演習26.3(5)-B：閉じた下方集合は切断でない"

Introduction "演習26.3(5)-B：閉じた下方集合は切断でない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(5)-B：閉じた下方集合は切断でない。 -/
Statement (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  Hint "切断であると仮定します。"
  intro h
  Hint "境目自身が集合に入っています。"
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  Hint "境目より大きい元が存在するはずです。"
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  Hint "所属条件を展開します。"
  change y ≤ r at hy
  Hint "矛盾です。"
  exact (not_lt_of_ge hy) hlt

NewTheorem TextII.cutTwoLarger

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

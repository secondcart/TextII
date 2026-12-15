import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 20
Title "演習24.3(2)-B：半開区間には最小元がない"

Introduction "演習24.3(2)-B：半開区間には最小元がない。仮定と証明目標を確認しましょう。"

/-- 演習24.3(2)-B：半開区間には最小元がない。 -/
Statement : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  Hint "最小元が存在すると仮定します。"
  intro he
  Hint "最小元と所属と最小性を取り出します。"
  rcases he with ⟨m, hm, hmin⟩
  Hint "半分も同じ集合に属することを示します。"
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  Hint "最小性を半分の値に適用します。"
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  Hint "元の値は正です。"
  change 0 < m ∧ m ≤ 1 at hm
  Hint "正の値が自分の半分以下になることはありません。"
  linarith [hm.1]

NewTheorem TextII.positiveHalfMem

Conclusion "演習24.3(2)-B：半開区間には最小元がないを証明できました。"

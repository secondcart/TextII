import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 21
Title "閉区間の中で正の元を半分にする"

Introduction "閉区間の中で正の元を半分にする。仮定と証明目標を確認しましょう。"

/-- 閉区間の中で正の元を半分にする。 -/
Statement (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  Hint "部分型の元が閉区間に属する証明を取り出します。"
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  Hint "半分の値について閉区間の条件を示します。"
  change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1
  Hint "二つの不等式に分けます。"
  constructor
  Hint "半分は非負です。"
  linarith [hm]
  Hint "半分は1以下です。"
  linarith [hbound.2]

NewTheorem TextII.positiveIntervalNoLeast

Conclusion "閉区間の中で正の元を半分にするを証明できました。"

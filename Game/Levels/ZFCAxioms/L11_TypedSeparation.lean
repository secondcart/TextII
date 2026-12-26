import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 11
Title "型付き集合を条件で絞る"

Introduction "
第22回第1問で出席者を提出条件で絞りました。`A : Set α` と条件 `P` だけから、どんな集合が作れましたか。
"

/-- 型付き集合を条件で絞る。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  Hint "第22回第1問の `TextII.restrictSet` に範囲と条件を指定しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.restrictSet {A} {P}, ?_⟩`"
  refine ⟨TextII.restrictSet A P, ?_⟩
  Hint "所属の同値を確かめる元を固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "いま作った集合の定義を読むと、同値の左右はどうなっていますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.typedSeparation
DisabledTheorem TextII.typedSeparation

Conclusion "
### 証明を振り返る
`TextII.restrictSet A P` は `x ∈ A ∧ P x` を所属条件とする集合です。`Set α` では、述語を書けばこの集合を直接定義できます。
"

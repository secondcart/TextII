import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 38
Title "演習17.8-B：任意の相異なる三元の要素数"

Introduction "第9回で利用した三元 Finset の要素数定理を再利用します。二元集合も同様に証明します。"

/-- 演習17.8-B：任意の相異なる三元の要素数。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  Hint "二つの要素数を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "三元が相異なることを定理に渡します。"
  Hint (hidden := true) "入力例：`exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩`。変数名は画面に合わせてください。"
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  Hint "二元が相異なることを定理に渡します。"
  Hint (hidden := true) "入力例：`exact Finset.card_pair_eq_two_iff.mpr hab`。変数名は画面に合わせてください。"
  exact Finset.card_pair_eq_two_iff.mpr hab

NewTheorem Finset.card_pair_eq_two_iff

Conclusion "三元集合は3個、二元集合は2個です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの要素数を分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 三元が相異なることを定理に渡します。 Lean：`exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩`\n3. 得られた証明を現在の結論に適用する。 二元が相異なることを定理に渡します。 Lean：`exact Finset.card_pair_eq_two_iff.mpr hab`"

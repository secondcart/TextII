import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 38
Title "任意の相異なる三元の要素数"

Introduction "
第9回で利用した三元 Finset の要素数定理を再利用します。二元集合も同様に証明します。
"

/-- 任意の相異なる三元の要素数。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  Hint (strict := true) "二つの要素数を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "三元が相異なることを定理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finset.card_triple_eq_three_iff.mpr ⟨{hab}, {hac}, {hbc}⟩`"
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  Hint (strict := true) "二元が相異なることを定理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finset.card_pair_eq_two_iff.mpr {hab}`"
  exact Finset.card_pair_eq_two_iff.mpr hab

NewTheorem Finset.card_pair_eq_two_iff

Conclusion "
### 紙の証明
まず c だけの集合は 1 元である。b は c と異なるので、それを加えると 2 元になる。さらに a はそのどちらとも異なるので 3 元になる。同様に a と b だけなら 2 元である。
"

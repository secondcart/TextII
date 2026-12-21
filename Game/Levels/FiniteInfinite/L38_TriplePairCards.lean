import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 38
Title "三元集合と二元集合の要素数"

Introduction "
第37問の番号を a、b、c という名前に替えます。`Finset` は重複を数えないので、三つ、二つと数えるためにどの相異なる条件が必要でしょうか。
"

/-- 三元集合と二元集合の要素数。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  Hint "二つの要素数を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "三元が相異なることを定理に渡します。"
  Hint (hidden := true) "入力例　`exact Finset.card_triple_eq_three_iff.mpr ⟨{hab}, {hac}, {hbc}⟩`"
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  Hint "二元が相異なることを定理に渡します。"
  Hint (hidden := true) "入力例　`exact Finset.card_pair_eq_two_iff.mpr {hab}`"
  exact Finset.card_pair_eq_two_iff.mpr hab

NewTheorem Finset.card_pair_eq_two_iff

Conclusion "
### 紙の証明
まず c だけの集合に b を加えます。b は c と異なるので、元は二つになります。さらに a はどちらとも異なるので、加えると三つになります。同様に、a と b だけなら二つです。
"

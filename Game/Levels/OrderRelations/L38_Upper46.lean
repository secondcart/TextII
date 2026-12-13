import Game.Topics.OrderRelations

World "OrderRelations"
Level 38
Title "演習12.5-A：上界は12の正の倍数"

Introduction "教科書に合わせ台集合を正の自然数にします。0 は上界候補に含まれません。"

/-- 演習12.5-A：上界は12の正の倍数。表示された命題を証明してください。 -/
Statement (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  Hint "上界と12の倍数の同値を二方向に分けます。"
  constructor
  Hint "u が上界だと仮定します。"
  intro h
  Hint "4 が u を割り切ることを得ます。"
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  Hint "6 が u を割り切ることを得ます。"
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  Hint "最小公倍数の定理を逆方向に適用します。"
  apply (TextII.dvd12Iff u.val).mpr
  Hint "二つの整除条件を組み合わせます。"
  exact ⟨h4, h6⟩
  Hint "12 の倍数と仮定し B46 の任意の元を取ります。"
  intro h b hb
  Hint "4 と 6 が u の値を割り切ります。"
  have hd := (TextII.dvd12Iff u.val).mp h
  Hint "B46 の元は 4 か 6 です。"
  change b = TextII.p4 ∨ b = TextII.p6 at hb
  Hint "二つの場合に分けます。"
  rcases hb with heq | heq
  Hint "b を p4 に置き換えます。"
  subst b
  Hint "4 の整除条件を使います。"
  exact hd.1
  Hint "b を p6 に置き換えます。"
  subst b
  Hint "6 の整除条件を使います。"
  exact hd.2

NewDefinition TextII.p4 TextII.p6 TextII.B46
NewTheorem TextII.dvd12Iff

Conclusion "上界全体は 12,24,36,... です。"

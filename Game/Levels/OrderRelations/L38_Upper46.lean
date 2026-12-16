import Game.Topics.OrderRelations

World "OrderRelations"
Level 38
Title "上界は12の正の倍数"

Introduction "
順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

本問に合わせ台集合を正の自然数にします。0 は上界候補に含まれません。
"

/-- 上界は12の正の倍数。 -/
Statement (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  Hint (strict := true) "上界と12の倍数の同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{u} が上界だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "4 が {u} を割り切ることを得ます。途中で使う `TextII.dvdOrder TextII.p4 {u}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : TextII.dvdOrder TextII.p4 {u} := {h} TextII.p4 (Or.inl rfl)`"
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  Hint (strict := true) "6 が {u} を割り切ることを得ます。途中で使う `TextII.dvdOrder TextII.p6 {u}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h6 : TextII.dvdOrder TextII.p6 {u} := {h} TextII.p6 (Or.inr rfl)`"
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  Hint (strict := true) "最小公倍数の定理を逆方向に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.dvd12Iff {u}.val).mpr`"
  apply (TextII.dvd12Iff u.val).mpr
  Hint (strict := true) "二つの整除条件を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{h4}, {h6}⟩`"
  exact ⟨h4, h6⟩
  Hint (strict := true) "12 の倍数と仮定し B46 の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h b hb`"
  intro h b hb
  Hint (strict := true) "4 と 6 が {u} の値を割り切ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hd := (TextII.dvd12Iff {u}.val).mp {h}`"
  have hd := (TextII.dvd12Iff u.val).mp h
  Hint (strict := true) "二つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hb} with heq | heq`"
  rcases hb with heq | heq
  Hint (strict := true) "{b} を p4 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {b}`"
  subst b
  Hint (strict := true) "目標は `TextII.dvdOrder TextII.p4 {u}` です。4 の整除条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hd}.1`"
  exact hd.1
  Hint (strict := true) "{b} を p6 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {b}`"
  subst b
  Hint (strict := true) "目標は `TextII.dvdOrder TextII.p6 {u}` です。6 の整除条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hd}.2`"
  exact hd.2

NewDefinition TextII.p4 TextII.p6 TextII.B46
NewTheorem TextII.dvd12Iff

Conclusion "
### 紙の証明
上界である条件は、4 と 6 の両方で割り切れることです。最小公倍数が 12 なのでこれは 12 の倍数であることと同値です。逆に 12 の倍数なら確かに 4 と 6 の公倍数です。
"

import Game.Topics.OrderRelations

World "OrderRelations"
Level 38
Title "整除順序の上界と 12 の倍数"

Introduction "
正の自然数の整除順序で `TextII.B46 = {TextII.p4, TextII.p6}` の上界を調べます。画面の `12 ∣ ↑u` は `12 ∣ u.val` と書けます。

`Or.inl rfl` は 4、`Or.inr rfl` は 6 がこの集合に属することを示します。第25問の包含の代わりに、今回はどの整除が得られますか。
"

/-- 整除順序の上界と 12 の倍数。 -/
Statement (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  Hint "上界と12の倍数の同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{u} が上界だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "上界の条件を 4 に適用します。4 と {u} のどちらがどちらを割り切りますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : TextII.dvdOrder TextII.p4 {u} := {h} TextII.p4 (Or.inl rfl)`"
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  Hint (strict := true) "次は集合の二番目の元に上界の条件を適用し、{u} が公倍数であることを確認しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h6 : TextII.dvdOrder TextII.p6 {u} := {h} TextII.p6 (Or.inr rfl)`"
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  Hint "最小公倍数の定理を逆方向に適用します。"
  Hint (hidden := true) "入力例　`apply (TextII.dvd12Iff {u}.val).mpr`"
  apply (TextII.dvd12Iff u.val).mpr
  Hint "二つの整除条件を組み合わせます。"
  Hint (hidden := true) "入力例　`exact ⟨{h4}, {h6}⟩`"
  exact ⟨h4, h6⟩
  Hint "12 の倍数と仮定し `B46` の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro h b hb`"
  intro h b hb
  Hint (strict := true) "4 と 6 が {u} の値を割り切ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hd := (TextII.dvd12Iff {u}.val).mp {h}`"
  have hd := (TextII.dvd12Iff u.val).mp h
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hb} with heq | heq`"
  rcases hb with heq | heq
  Hint "{b} を `p4` に置き換えます。"
  Hint (hidden := true) "入力例　`subst {b}`"
  subst b
  Hint "目標は `TextII.dvdOrder TextII.p4 {u}` です。4 の整除条件を使います。"
  Hint (hidden := true) "入力例　`exact {hd}.1`"
  exact hd.1
  Hint "{b} を `p6` に置き換えます。"
  Hint (hidden := true) "入力例　`subst {b}`"
  subst b
  Hint "目標は `TextII.dvdOrder TextII.p6 {u}` です。6 の整除条件を使います。"
  Hint (hidden := true) "入力例　`exact {hd}.2`"
  exact hd.2

NewDefinition TextII.p4 TextII.p6 TextII.B46
NewTheorem TextII.dvd12Iff

Conclusion "
### 紙の証明
上界である条件は、4 と 6 の両方で割り切れることです。最小公倍数が 12 なのでこれは 12 の倍数であることと同値です。逆に 12 の倍数なら確かに 4 と 6 の公倍数です。
"

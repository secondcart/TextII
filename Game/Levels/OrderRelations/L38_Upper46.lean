import Game.Topics.OrderRelations

World "OrderRelations"
Level 38
Title "演習12.5-A：上界は12の正の倍数"

Introduction "教科書に合わせ台集合を正の自然数にします。0 は上界候補に含まれません。"

/-- 演習12.5-A：上界は12の正の倍数。表示された命題を証明してください。 -/
Statement (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  Hint "上界と12の倍数の同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "u が上界だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "4 が u を割り切ることを得ます。"
  Hint (hidden := true) "入力例：`have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)`。変数名は画面に合わせてください。"
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  Hint (strict := true) "6 が u を割り切ることを得ます。"
  Hint (hidden := true) "入力例：`have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)`。変数名は画面に合わせてください。"
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  Hint "最小公倍数の定理を逆方向に適用します。"
  Hint (hidden := true) "入力例：`apply (TextII.dvd12Iff u.val).mpr`。変数名は画面に合わせてください。"
  apply (TextII.dvd12Iff u.val).mpr
  Hint "二つの整除条件を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨h4, h6⟩`。変数名は画面に合わせてください。"
  exact ⟨h4, h6⟩
  Hint "12 の倍数と仮定し B46 の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro h b hb`。変数名は画面に合わせてください。"
  intro h b hb
  Hint (strict := true) "4 と 6 が u の値を割り切ります。"
  Hint (hidden := true) "入力例：`have hd := (TextII.dvd12Iff u.val).mp h`。変数名は画面に合わせてください。"
  have hd := (TextII.dvd12Iff u.val).mp h
  Hint "B46 の元は 4 か 6 です。"
  Hint (hidden := true) "入力例：`change b = TextII.p4 ∨ b = TextII.p6 at hb`。変数名は画面に合わせてください。"
  change b = TextII.p4 ∨ b = TextII.p6 at hb
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hb with heq | heq`。変数名は画面に合わせてください。"
  rcases hb with heq | heq
  Hint "b を p4 に置き換えます。"
  Hint (hidden := true) "入力例：`subst b`。変数名は画面に合わせてください。"
  subst b
  Hint "4 の整除条件を使います。"
  Hint (hidden := true) "入力例：`exact hd.1`。変数名は画面に合わせてください。"
  exact hd.1
  Hint "b を p6 に置き換えます。"
  Hint (hidden := true) "入力例：`subst b`。変数名は画面に合わせてください。"
  subst b
  Hint "6 の整除条件を使います。"
  Hint (hidden := true) "入力例：`exact hd.2`。変数名は画面に合わせてください。"
  exact hd.2

NewDefinition TextII.p4 TextII.p6 TextII.B46
NewTheorem TextII.dvd12Iff

Conclusion "上界全体は 12,24,36,... です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上界と12の倍数の同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 u が上界だと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 4 が u を割り切ることを得ます。 Lean：`have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)`\n4. 後で利用する中間結果を証明する。 6 が u を割り切ることを得ます。 Lean：`have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)`\n5. 結論を導く定理の前提を新たな目標とする。 最小公倍数の定理を逆方向に適用します。 Lean：`apply (TextII.dvd12Iff u.val).mpr`\n6. 得られた証明を現在の結論に適用する。 二つの整除条件を組み合わせます。 Lean：`exact ⟨h4, h6⟩`\n7. 仮定を置くか、任意の対象を固定する。 12 の倍数と仮定し B46 の任意の元を取ります。 Lean：`intro h b hb`\n8. 後で利用する中間結果を証明する。 4 と 6 が u の値を割り切ります。 Lean：`have hd := (TextII.dvd12Iff u.val).mp h`\n9. 定義上等しい具体的な式に読み替える。 B46 の元は 4 か 6 です。 Lean：`change b = TextII.p4 ∨ b = TextII.p6 at hb`\n10. 仮定を分解し、必要な証人や条件を取り出す。 二つの場合に分けます。 Lean：`rcases hb with heq | heq`\n11. 等しい対象を置き換える。 b を p4 に置き換えます。 Lean：`subst b`\n12. 得られた証明を現在の結論に適用する。 4 の整除条件を使います。 Lean：`exact hd.1`\n13. 等しい対象を置き換える。 b を p6 に置き換えます。 Lean：`subst b`\n14. 得られた証明を現在の結論に適用する。 6 の整除条件を使います。 Lean：`exact hd.2`"

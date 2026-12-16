import Game.Topics.OrderRelations

World "OrderRelations"
Level 25
Title "一点集合二つの上界の条件"

Introduction "本文177ページの例を Set ℕ 全体で考えます。教科書の台集合は 1,2,3 の冪集合なので、そこでの上界はさらにその部分集合に制限されます。"

/-- 一点集合二つの上界の条件。表示された命題を証明してください。 -/
Statement (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "U が上界だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "一つ目の一点集合が U に含まれます。"
  Hint (hidden := true) "入力例：`have h1 : (\\{1} : Set ℕ) ⊆ U := h \\{1} (Or.inl rfl)`。変数名は画面に合わせてください。"
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  Hint (strict := true) "二つ目の一点集合も含まれます。"
  Hint (hidden := true) "入力例：`have h2 : (\\{2} : Set ℕ) ⊆ U := h \\{2} (Or.inr rfl)`。変数名は画面に合わせてください。"
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  Hint "1 と 2 の所属を個別に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "1 の所属を示します。"
  Hint (hidden := true) "入力例：`exact h1 (Set.mem_singleton_iff.mpr rfl)`。変数名は画面に合わせてください。"
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  Hint "2 の所属を示します。"
  Hint (hidden := true) "入力例：`exact h2 (Set.mem_singleton_iff.mpr rfl)`。変数名は画面に合わせてください。"
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  Hint "二つの所属を仮定し、任意のブロックの元を取ります。"
  Hint (hidden := true) "入力例：`intro h S hS x hx`。変数名は画面に合わせてください。"
  intro h S hS x hx
  Hint "ブロックは二つの一点集合のどちらかです。"
  Hint (hidden := true) "入力例：`change S = (\\{1} : Set ℕ) ∨ S = \\{2} at hS`。変数名は画面に合わせてください。"
  change S = ({1} : Set ℕ) ∨ S = {2} at hS
  Hint "二つの候補に場合分けします。"
  Hint (hidden := true) "入力例：`rcases hS with heq | heq`。変数名は画面に合わせてください。"
  rcases hS with heq | heq
  Hint "一つ目の一点集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint (strict := true) "その元は 1 に等しいです。"
  Hint (hidden := true) "入力例：`have he : x = 1 := Set.mem_singleton_iff.mp hx`。変数名は画面に合わせてください。"
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  Hint "x を 1 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "仮定から所属を得ます。"
  Hint (hidden := true) "入力例：`exact h.1`。変数名は画面に合わせてください。"
  exact h.1
  Hint "二つ目の一点集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint (strict := true) "その元は 2 に等しいです。"
  Hint (hidden := true) "入力例：`have he : x = 2 := Set.mem_singleton_iff.mp hx`。変数名は画面に合わせてください。"
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  Hint "x を 2 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "仮定から所属を得ます。"
  Hint (hidden := true) "入力例：`exact h.2`。変数名は画面に合わせてください。"
  exact h.2

NewDefinition TextII.singletons12

Conclusion "上界は 1 と 2 を含む集合です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 U が上界だと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 一つ目の一点集合が U に含まれます。 Lean：`have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)`\n4. 後で利用する中間結果を証明する。 二つ目の一点集合も含まれます。 Lean：`have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)`\n5. 結論を構成する条件を個別に示す。 1 と 2 の所属を個別に示します。 Lean：`constructor`\n6. 得られた証明を現在の結論に適用する。 1 の所属を示します。 Lean：`exact h1 (Set.mem_singleton_iff.mpr rfl)`\n7. 得られた証明を現在の結論に適用する。 2 の所属を示します。 Lean：`exact h2 (Set.mem_singleton_iff.mpr rfl)`\n8. 仮定を置くか、任意の対象を固定する。 二つの所属を仮定し、任意のブロックの元を取ります。 Lean：`intro h S hS x hx`\n9. 定義上等しい具体的な式に読み替える。 ブロックは二つの一点集合のどちらかです。 Lean：`change S = ({1} : Set ℕ) ∨ S = {2} at hS`\n10. 仮定を分解し、必要な証人や条件を取り出す。 二つの候補に場合分けします。 Lean：`rcases hS with heq | heq`\n11. 等しい対象を置き換える。 一つ目の一点集合に置き換えます。 Lean：`subst S`\n12. 後で利用する中間結果を証明する。 その元は 1 に等しいです。 Lean：`have he : x = 1 := Set.mem_singleton_iff.mp hx`\n13. 等しい対象を置き換える。 x を 1 に置き換えます。 Lean：`subst x`\n14. 得られた証明を現在の結論に適用する。 仮定から所属を得ます。 Lean：`exact h.1`\n15. 等しい対象を置き換える。 二つ目の一点集合に置き換えます。 Lean：`subst S`\n16. 後で利用する中間結果を証明する。 その元は 2 に等しいです。 Lean：`have he : x = 2 := Set.mem_singleton_iff.mp hx`\n17. 等しい対象を置き換える。 x を 2 に置き換えます。 Lean：`subst x`\n18. 得られた証明を現在の結論に適用する。 仮定から所属を得ます。 Lean：`exact h.2`"

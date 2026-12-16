import Game.Topics.OrderRelations

World "OrderRelations"
Level 27
Title "確認問題：下界は空集合だけ"

Introduction "本文177ページの確認問題です。二つの一点集合の共通部分は空集合です。"

/-- 確認問題：下界は空集合だけ。表示された命題を証明してください。 -/
Statement (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "L が下界だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "L は第一の一点集合に含まれます。"
  Hint (hidden := true) "入力例：`have h1 : L ⊆ (\\{1} : Set ℕ) := h \\{1} (Or.inl rfl)`。変数名は画面に合わせてください。"
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  Hint (strict := true) "第二の一点集合にも含まれます。"
  Hint (hidden := true) "入力例：`have h2 : L ⊆ (\\{2} : Set ℕ) := h \\{2} (Or.inr rfl)`。変数名は画面に合わせてください。"
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  Hint "双方向の包含から等号を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "L の元 x を仮定します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "第一の包含から x = 1 を得ます。"
  Hint (hidden := true) "入力例：`have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)`。変数名は画面に合わせてください。"
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  Hint (strict := true) "第二の包含から x = 2 を得ます。"
  Hint (hidden := true) "入力例：`have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)`。変数名は画面に合わせてください。"
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  Hint "矛盾を示します。"
  Hint (hidden := true) "入力例：`exfalso`。変数名は画面に合わせてください。"
  exfalso
  Hint "自然数 1 と 2 は異なります。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "空集合はどの集合にも含まれます。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset L`。変数名は画面に合わせてください。"
  exact Set.empty_subset L
  Hint "L = 空集合を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "L を空集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst L`。変数名は画面に合わせてください。"
  subst L
  Hint "任意のブロック S を取ります。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "空集合は任意の集合に含まれます。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset S`。変数名は画面に合わせてください。"
  exact Set.empty_subset S

NewTheorem TextII.singletonSup

Conclusion "下界全体は空集合だけを元とする集合です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 L が下界だと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 L は第一の一点集合に含まれます。 Lean：`have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)`\n4. 後で利用する中間結果を証明する。 第二の一点集合にも含まれます。 Lean：`have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)`\n5. 結論を導く定理の前提を新たな目標とする。 双方向の包含から等号を示します。 Lean：`apply Set.Subset.antisymm`\n6. 仮定を置くか、任意の対象を固定する。 L の元 x を仮定します。 Lean：`intro x hx`\n7. 後で利用する中間結果を証明する。 第一の包含から x = 1 を得ます。 Lean：`have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)`\n8. 後で利用する中間結果を証明する。 第二の包含から x = 2 を得ます。 Lean：`have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)`\n9. 現在のゴールに対応する証明操作を行う。 矛盾を示します。 Lean：`exfalso`\n10. 整数・自然数の線形算術を確認する。 自然数 1 と 2 は異なります。 Lean：`omega`\n11. 得られた証明を現在の結論に適用する。 空集合はどの集合にも含まれます。 Lean：`exact Set.empty_subset L`\n12. 仮定を置くか、任意の対象を固定する。 L = 空集合を仮定します。 Lean：`intro h`\n13. 等しい対象を置き換える。 L を空集合に置き換えます。 Lean：`subst L`\n14. 仮定を置くか、任意の対象を固定する。 任意のブロック S を取ります。 Lean：`intro S hS`\n15. 得られた証明を現在の結論に適用する。 空集合は任意の集合に含まれます。 Lean：`exact Set.empty_subset S`"

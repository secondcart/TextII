import Game.Topics.OrderRelations

World "OrderRelations"
Level 36
Title "演習12.4-C：冪集合は全順序でない"

Introduction "比較不能な二元を具体的に選びます。二つの一点集合を考えます。"

/-- 演習12.4-C：冪集合は全順序でない。表示された命題を証明してください。 -/
Statement : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  Hint "冪集合で任意の二元が比較可能だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "1 は X2 の元です。"
  Hint (hidden := true) "入力例：`have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl`。変数名は画面に合わせてください。"
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  Hint (strict := true) "2 も X2 の元です。"
  Hint (hidden := true) "入力例：`have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl`。変数名は画面に合わせてください。"
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  Hint (strict := true) "1 の一点集合は X2 に含まれます。"
  Hint (hidden := true) "入力例：`have hs : (\\{1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1`。変数名は画面に合わせてください。"
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  Hint (strict := true) "2 の一点集合も X2 に含まれます。"
  Hint (hidden := true) "入力例：`have ht : (\\{2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2`。変数名は画面に合わせてください。"
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  Hint "比較可能性を二つの一点集合に適用します。"
  Hint (hidden := true) "入力例：`rcases h _ hs _ ht with hst | hts`。変数名は画面に合わせてください。"
  rcases h _ hs _ ht with hst | hts
  Hint (strict := true) "第一の場合は 1 が 2 の一点集合に属します。"
  Hint (hidden := true) "入力例：`have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))`。変数名は画面に合わせてください。"
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  Hint "1 と 2 は異なります。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint (strict := true) "第二の場合は 2 が 1 の一点集合に属します。"
  Hint (hidden := true) "入力例：`have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))`。変数名は画面に合わせてください。"
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  Hint "こちらも矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.X2
NewTheorem TextII.singletonSubset

Conclusion "半順序であることと全順序であることは異なります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 冪集合で任意の二元が比較可能だと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 1 は X2 の元です。 Lean：`have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl`\n3. 後で利用する中間結果を証明する。 2 も X2 の元です。 Lean：`have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl`\n4. 後で利用する中間結果を証明する。 1 の一点集合は X2 に含まれます。 Lean：`have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1`\n5. 後で利用する中間結果を証明する。 2 の一点集合も X2 に含まれます。 Lean：`have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2`\n6. 仮定を分解し、必要な証人や条件を取り出す。 比較可能性を二つの一点集合に適用します。 Lean：`rcases h _ hs _ ht with hst | hts`\n7. 後で利用する中間結果を証明する。 第一の場合は 1 が 2 の一点集合に属します。 Lean：`have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))`\n8. 整数・自然数の線形算術を確認する。 1 と 2 は異なります。 Lean：`omega`\n9. 後で利用する中間結果を証明する。 第二の場合は 2 が 1 の一点集合に属します。 Lean：`have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))`\n10. 整数・自然数の線形算術を確認する。 こちらも矛盾します。 Lean：`omega`"

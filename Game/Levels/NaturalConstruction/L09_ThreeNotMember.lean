import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 9
Title "3 は0、1、2のどれでもない"

Introduction "0、1、2 は3に属します。3 がそのいずれかなら自己所属が生じます。正則性公理の帰結を仮定します。"

/-- 3 は0、1、2のどれでもない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint "3 が三元集合に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "三元集合への所属を等号の選言に直します。"
  Hint (hidden := true) "入力例：`rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h`。変数名は画面に合わせてください。"
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  Hint "自己所属を示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply hNo (TextII.threeOf z s)`。変数名は画面に合わせてください。"
  apply hNo (TextII.threeOf z s)
  Hint "3 の所属条件を利用します。"
  Hint (hidden := true) "入力例：`apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr`。変数名は画面に合わせてください。"
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  Hint "3 が0、1、2のいずれかに等しい場合に分けます。"
  Hint (hidden := true) "入力例：`rcases h with h0 | h1 | h2`。変数名は画面に合わせてください。"
  rcases h with h0 | h1 | h2
  Hint "0に等しい場合です。"
  Hint (hidden := true) "入力例：`exact Or.inl (Or.inl h0)`。変数名は画面に合わせてください。"
  exact Or.inl (Or.inl h0)
  Hint "1に等しい場合です。"
  Hint (hidden := true) "入力例：`exact Or.inl (Or.inr h1)`。変数名は画面に合わせてください。"
  exact Or.inl (Or.inr h1)
  Hint "2に等しい場合です。"
  Hint (hidden := true) "入力例：`exact Or.inr h2`。変数名は画面に合わせてください。"
  exact Or.inr h2

NewTheorem TextII.firstTwoMem

Conclusion "3 は0、1、2のどれでもないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 3 が三元集合に属すると仮定します。 Lean：`intro h`\n2. 等式または同値を用いて書き換える。 三元集合への所属を等号の選言に直します。 Lean：`rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h`\n3. 結論を導く定理の前提を新たな目標とする。 自己所属を示せば矛盾します。 Lean：`apply hNo (TextII.threeOf z s)`\n4. 結論を導く定理の前提を新たな目標とする。 3 の所属条件を利用します。 Lean：`apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr`\n5. 仮定を分解し、必要な証人や条件を取り出す。 3 が0、1、2のいずれかに等しい場合に分けます。 Lean：`rcases h with h0 | h1 | h2`\n6. 得られた証明を現在の結論に適用する。 0に等しい場合です。 Lean：`exact Or.inl (Or.inl h0)`\n7. 得られた証明を現在の結論に適用する。 1に等しい場合です。 Lean：`exact Or.inl (Or.inr h1)`\n8. 得られた証明を現在の結論に適用する。 2に等しい場合です。 Lean：`exact Or.inr h2`"

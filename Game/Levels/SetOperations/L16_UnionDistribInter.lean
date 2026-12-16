import Game.Topics.SetOperations

World "SetOperations"
Level 16
Title "分配法則：和集合が外側"

Introduction "命題7.3の第二式。講座の構成的な別証明を採用します。与えられた選言を分解すれば、一般の排中律を利用する必要はありません。"

/-- 分配法則：和集合が外側。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))` と展開します。"
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ha | ⟨hb, hc⟩` で場合分けします。"
  rcases h with ha | ⟨hb, hc⟩
  Hint "A に属すれば両方の和集合に属します。。"
  Hint (hidden := true) "A に属すれば両方の和集合に属します。`exact ⟨Or.inl {ha}, Or.inl {ha}⟩`。"
  exact ⟨Or.inl ha, Or.inl ha⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "B と C に属する場合は `exact ⟨Or.inr {hb}, Or.inr {hc}⟩`。"
  exact ⟨Or.inr hb, Or.inr hc⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hab, hac⟩` で二つの選言を取り出します。"
  rcases h with ⟨hab, hac⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hab} with ha | hb` で一つ目を場合分けします。"
  rcases hab with ha | hb
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "A の場合は `exact Or.inl {ha}`。"
  exact Or.inl ha
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "B の場合には二つ目も分解します。`rcases {hac} with ha | hc`。"
  rcases hac with ha | hc
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "A の場合は `exact Or.inl {ha}`。"
  exact Or.inl ha
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "B と C の場合は `exact Or.inr ⟨{hb}, {hc}⟩`。"
  exact Or.inr ⟨hb, hc⟩

Conclusion "二種類の分配法則が成立します。今回の証明では by_cases ではなく、すでに与えられた選言を rcases で分解しました。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ha | ⟨hb, hc⟩`\n6. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨Or.inl ha, Or.inl ha⟩`\n7. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨Or.inr hb, Or.inr hc⟩`\n8. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n9. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hab, hac⟩`\n10. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hab with ha | hb`\n11. 得られた証明を現在の結論に適用する。 Lean：`exact Or.inl ha`\n12. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hac with ha | hc`\n13. 得られた証明を現在の結論に適用する。 Lean：`exact Or.inl ha`\n14. 得られた証明を現在の結論に適用する。 Lean：`exact Or.inr ⟨hb, hc⟩`"

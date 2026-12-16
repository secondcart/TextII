import Game.Topics.SetOperations

World "SetOperations"
Level 15
Title "分配法則：共通部分が外側"

Introduction "命題7.3の第一式。連言が選言に分配されることを集合に適用します。"

/-- 分配法則：共通部分が外側。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))` と展開します。"
  change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨ha, hbc⟩` で連言を分解します。"
  rcases h with ⟨ha, hbc⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hbc} with hb | hc` で選言を場合分けします。"
  rcases hbc with hb | hc
  Hint "選言の左側を示す。"
  Hint (hidden := true) "B の場合は `left`。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{ha}, {hb}⟩` で共通部分を示します。"
  exact ⟨ha, hb⟩
  Hint "選言の右側を示す。"
  Hint (hidden := true) "C の場合は `right`。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{ha}, {hc}⟩` で共通部分を示します。"
  exact ⟨ha, hc⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hc⟩` で二つの場合に分けます。"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "B の場合は `exact ⟨{ha}, Or.inl {hb}⟩`。"
  exact ⟨ha, Or.inl hb⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "C の場合は `exact ⟨{ha}, Or.inr {hc}⟩`。"
  exact ⟨ha, Or.inr hc⟩

Conclusion "第2ワールドの命題論理の分配法則と同じ構造です。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨ha, hbc⟩`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hbc with hb | hc`\n7. 選言の左側を示す。 Lean：`left`\n8. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨ha, hb⟩`\n9. 選言の右側を示す。 Lean：`right`\n10. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨ha, hc⟩`\n11. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n12. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩`\n13. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨ha, Or.inl hb⟩`\n14. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨ha, Or.inr hc⟩`"

import Game.Topics.SetOperations

World "SetOperations"
Level 19
Title "演習7.4：和集合を引く差集合"

Introduction "章末演習です。まず紙で所属条件を展開しましょう。第12問と同じ構造ですが、今回は論理版De Morganの法則を明示的に使い、教科書の同値変形を一段ずつ追います。"

/-- 演習7.4：和集合を引く差集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で集合の等号を所属条件の同値にします。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C))` と展開します。"
  change (x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C))
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]` で選言の否定を連言に変えます。"
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨ha, hnb, hnc⟩` で三つの条件を取り出します。"
  rcases h with ⟨ha, hnb, hnc⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨⟨{ha}, {hnb}⟩, ⟨{ha}, {hnc}⟩⟩` で A への所属を二回使います。"
  exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩` で必要な三条件を取り出します。"
  rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{ha}, {hnb}, {hnc}⟩` で連言を構成します。"
  exact ⟨ha, hnb, hnc⟩

NewTheorem TextII.symDiffEmptyIff TextII.interDistribUnion TextII.unionDistribInter TextII.relativeDeMorganInter

Conclusion "教科書の同値変形に対応する証明です。同じ証明を複数回使えます。第12問の定理を使う短い別解もあります。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C))`\n3. 等式または同値を用いて書き換える。 Lean：`rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨ha, hnb, hnc⟩`\n7. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩`\n8. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n9. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩`\n10. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨ha, hnb, hnc⟩`"

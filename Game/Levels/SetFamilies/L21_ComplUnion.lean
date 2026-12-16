import Game.Topics.SetFamilies

World "SetFamilies"
Level 21
Title "無限個のDe Morgan：和集合の補集合"

Introduction "定理8.2の第一式を型全体に対する補集合で示します。存在量化の否定は全称量化に変わります。"

/-- 無限個のDe Morgan：和集合の補集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)` で左の補集合を展開します。"
  change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion, Set.mem_iInter]` で量化記号へ変換します。"
  rw [Set.mem_iUnion, Set.mem_iInter]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i` で残りの補集合を展開します。"
  change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で存在命題の否定を仮定します。"
  intro h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro i hi` で任意の添字と所属を仮定します。"
  intro i hi
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h} ⟨{i}, {hi}⟩` で存在が矛盾します。"
  exact h ⟨i, hi⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h hex`。"
  intro h hex
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hex} with ⟨i, hi⟩` で添字を取り出します。"
  rcases hex with ⟨i, hi⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h} {i} {hi}` で所属と非所属の矛盾を得ます。"
  exact h i hi

NewTheorem TextII.positiveOpenInter

Conclusion "この論理的な変形は一般の排中律を必要としません。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)`\n3. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion, Set.mem_iInter]`\n4. 定義上等しい具体的な式に読み替える。 Lean：`change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i`\n5. 結論を構成する条件を個別に示す。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n7. 仮定を置くか、任意の対象を固定する。 Lean：`intro i hi`\n8. 得られた証明を現在の結論に適用する。 Lean：`exact h ⟨i, hi⟩`\n9. 仮定を置くか、任意の対象を固定する。 Lean：`intro h hex`\n10. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hex with ⟨i, hi⟩`\n11. 得られた証明を現在の結論に適用する。 Lean：`exact h i hi`"

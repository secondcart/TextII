import Game.Topics.SetFamilies

World "SetFamilies"
Level 12
Title "全体集合 U を明示した空の和集合"

Introduction "relUnion U A は U に属し、かつある添字の集合に属する元を集めます。教科書の全体集合を定義の中に保持します。"

/-- 全体集合 U を明示した空の和集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件の同値にします。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False` で定義を展開します。"
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で所属を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, i, hi⟩` で存在する添字を取り出します。"
  rcases h with ⟨hu, i, hi⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact IsEmpty.false {i}` で矛盾します。"
  exact IsEmpty.false i
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro hf`。"
  intro hf
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim {hf}` を使います。"
  exact False.elim hf

NewDefinition TextII.relUnion

Conclusion "U が何であっても、空の和集合は空集合です。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, i, hi⟩`\n6. 得られた証明を現在の結論に適用する。 Lean：`exact IsEmpty.false i`\n7. 仮定を置くか、任意の対象を固定する。 Lean：`intro hf`\n8. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim hf`"

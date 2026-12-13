import Game.Topics.SetFamilies

World "SetFamilies"
Level 12
Title "全体集合 U を明示した空の和集合"

Introduction "relUnion U A は U に属し、かつある添字の集合に属する元を集めます。教科書の全体集合を定義の中に保持します。"

/-- 全体集合 U を明示した空の和集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  Hint "`ext x` で所属条件の同値にします。"
  ext x
  Hint "`change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False` で定義を展開します。"
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で所属を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨hu, i, hi⟩` で存在する添字を取り出します。"
  rcases h with ⟨hu, i, hi⟩
  Hint "`exact IsEmpty.false {i}` で矛盾します。"
  exact IsEmpty.false i
  Hint "逆方向です。`intro hf`。"
  intro hf
  Hint "`exact False.elim {hf}` を使います。"
  exact False.elim hf

NewDefinition TextII.relUnion

Conclusion "U が何であっても、空の和集合は空集合です。"

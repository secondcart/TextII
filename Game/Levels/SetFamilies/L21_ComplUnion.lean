import Game.Topics.SetFamilies

World "SetFamilies"
Level 21
Title "無限個のDe Morgan：和集合の補集合"

Introduction "定理8.2の第一式を型全体に対する補集合で示します。存在量化の否定は全称量化に変わります。"

/-- 無限個のDe Morgan：和集合の補集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)` で左の補集合を展開します。"
  change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)
  Hint "`rw [Set.mem_iUnion, Set.mem_iInter]` で量化記号へ変換します。"
  rw [Set.mem_iUnion, Set.mem_iInter]
  Hint "`change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i` で残りの補集合を展開します。"
  change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で存在命題の否定を仮定します。"
  intro h
  Hint "`intro i hi` で任意の添字と所属を仮定します。"
  intro i hi
  Hint "`exact {h} ⟨{i}, {hi}⟩` で存在が矛盾します。"
  exact h ⟨i, hi⟩
  Hint "逆方向です。`intro h hex`。"
  intro h hex
  Hint "`rcases {hex} with ⟨i, hi⟩` で添字を取り出します。"
  rcases hex with ⟨i, hi⟩
  Hint "`exact {h} {i} {hi}` で所属と非所属の矛盾を得ます。"
  exact h i hi

NewTheorem TextII.positiveOpenInter

Conclusion "この論理的な変形は一般の排中律を必要としません。"
